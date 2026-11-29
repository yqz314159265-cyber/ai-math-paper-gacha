"""Run one Lean or audit process tree at a time using a Windows job memory limit."""

import argparse
import ctypes
from ctypes import wintypes
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


class BasicLimits(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_longlong), ("PerJobUserTimeLimit", ctypes.c_longlong),
        ("LimitFlags", wintypes.DWORD), ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", wintypes.DWORD),
        ("Affinity", ctypes.c_size_t), ("PriorityClass", wintypes.DWORD), ("SchedulingClass", wintypes.DWORD),
    ]


class IoCounters(ctypes.Structure):
    _fields_ = [(field, ctypes.c_ulonglong) for field in
                ("ReadOperations", "WriteOperations", "OtherOperations", "ReadBytes", "WriteBytes", "OtherBytes")]


class ExtendedLimits(ctypes.Structure):
    _fields_ = [("Basic", BasicLimits), ("Io", IoCounters), ("ProcessMemoryLimit", ctypes.c_size_t),
                ("JobMemoryLimit", ctypes.c_size_t), ("PeakProcessMemory", ctypes.c_size_t),
                ("PeakJobMemory", ctypes.c_size_t)]


def bind(library, name, arg_types, result_type):
    fn = getattr(library, name)
    fn.argtypes = arg_types
    fn.restype = result_type
    return fn


def checked(result):
    if not result:
        raise ctypes.WinError(ctypes.get_last_error())
    return result


def run_child(command, env, log, limit, system_volume):
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    ntdll = ctypes.WinDLL("ntdll", use_last_error=True)
    handle, ptr, dword = wintypes.HANDLE, wintypes.LPVOID, wintypes.DWORD
    create = bind(kernel, "CreateJobObjectW", [ptr, wintypes.LPCWSTR], handle)
    configure = bind(kernel, "SetInformationJobObject", [handle, ctypes.c_int, ptr, dword], wintypes.BOOL)
    assign = bind(kernel, "AssignProcessToJobObject", [handle, handle], wintypes.BOOL)
    resume = bind(ntdll, "NtResumeProcess", [handle], ctypes.c_long)
    query = bind(kernel, "QueryInformationJobObject",
                 [handle, ctypes.c_int, ptr, dword, ptr], wintypes.BOOL)
    close = bind(kernel, "CloseHandle", [handle], wintypes.BOOL)
    job = checked(create(None, None))
    proc = None
    try:
        config = ExtendedLimits()
        # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_JOB_MEMORY
        config.Basic.LimitFlags = 0x2000 | 0x200
        config.JobMemoryLimit = limit * 1024**2
        checked(configure(job, 9, ctypes.byref(config), ctypes.sizeof(config)))
        with log.open("w", encoding="utf-8") as stream:
            # CREATE_SUSPENDED prevents children from escaping before assignment.
            proc = subprocess.Popen(command, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    creationflags=0x4)
            checked(assign(job, proc._handle))
            if resume(proc._handle) != 0:
                raise RuntimeError("Windows could not resume the assigned process")
            while proc.poll() is None:
                if shutil.disk_usage(system_volume).free < 10 * 1024**3:
                    raise RuntimeError("System drive fell below 10 GiB; interrupted the job")
                time.sleep(0.5)
        stats = ExtendedLimits()
        checked(query(job, 9, ctypes.byref(stats), ctypes.sizeof(stats), None))
        print(f"exit={proc.returncode} peak={stats.PeakJobMemory // 1024**2} MiB log={log}")
        return proc.returncode
    finally:
        close(job)
        if proc is not None and proc.poll() is None:
            proc.kill()
            proc.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime", type=Path, required=True, help="volume for Elan, caches and temporary files")
    parser.add_argument("--limit-mib", type=int, default=7168)
    parser.add_argument("--log", type=Path, required=True, help="log filename within the runtime directory")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if os.name != "nt":
        parser.error("This runner uses Windows job objects.")
    import msvcrt

    runtime = args.runtime.resolve()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command or args.limit_mib <= 0:
        parser.error("Specify a command and a positive memory limit.")
    log = (runtime / args.log).resolve()
    if not log.is_relative_to(runtime):
        parser.error("--log must resolve inside the runtime directory.")
    temp = runtime / "tmp"
    temp.mkdir(parents=True, exist_ok=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.update(ELAN_HOME=str(runtime / "elan"), TEMP=str(temp), TMP=str(temp),
               XDG_CACHE_HOME=str(runtime / "cache"), MATHLIB_CACHE_DIR=str(runtime / "cache" / "mathlib"),
               LEAN_NUM_THREADS="1", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env["PATH"] = str(runtime / "elan" / "bin") + os.pathsep + env["PATH"]
    command[0] = shutil.which(command[0], path=env["PATH"]) or command[0]
    system_volume = Path(os.environ.get("SystemRoot", "C:/Windows")).anchor
    with (temp / "gacha-build.lock").open("a+b") as lock:
        lock.seek(0)
        msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        if shutil.disk_usage(system_volume).free < 12 * 1024**3:
            raise RuntimeError("System drive has less than 12 GiB available before startup.")
        return run_child(command, env, log, args.limit_mib, system_volume)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError) as exc:
        sys.exit(str(exc))
