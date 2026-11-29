"""Run research turns with a local JSON-in/JSON-out worker process and durable receipts."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from coordinator import Coordinator, CoordinatorError, atomic_json, load_state, state_lock


def run_turn(args, command):
    state = load_state(args.state)
    existing = [row for row in state["attempts"].values()
                if row.get("owner") == args.worker and row["status"] == "open"]
    if len(existing) > 1:
        raise ValueError("One worker owns multiple active attempts.")
    coordinator = Coordinator(args.state)
    card = existing[0] if existing else coordinator.draw(args.worker)
    # Candidate progress on another card must not change this task's identity.
    key = hashlib.sha256(json.dumps([args.worker, card["id"], card["rounds"]],
                                   ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:24]
    folder = args.runtime / "worker-turns" / key
    folder.mkdir(parents=True, exist_ok=True)
    request = {"revision": state["upstream_revision"], "attempt": card,
               "upstream": str(args.upstream.resolve()), "workspace": str(args.state.resolve().parents[1]),
               "work_dir": str(folder), "turn_key": key}
    response = folder / "response.json"
    with state_lock(folder / "worker"):
        current = load_state(args.state)["attempts"][card["id"]]
        if current.get("owner") != args.worker or current["rounds"] != card["rounds"]:
            raise ValueError("Assignment changed before execution; reload the portfolio.")
        if not response.exists():
            atomic_json(folder / "request.json", request)
            proc = subprocess.run(command, input=json.dumps(request, ensure_ascii=False),
                                  text=True, encoding="utf-8", capture_output=True,
                                  cwd=request["workspace"])
            (folder / "stderr.log").write_text(proc.stderr, encoding="utf-8")
            if proc.returncode:
                raise RuntimeError(f"Worker exited {proc.returncode}; assignment retained at {folder}")
            output = json.loads(proc.stdout)
            required = ("attempt_id", "action", "next_action", "route", "disposition")
            if not isinstance(output, dict) or any(not isinstance(output.get(k), str)
                                                    or not output[k].strip() for k in required):
                raise ValueError("Incomplete worker response; assignment retained.")
            if output["attempt_id"] != card["id"] or output["disposition"] not in {
                    "continue", "release", "solved", "disproved"}:
                raise ValueError("Response does not match the assigned card or disposition.")
            if output["disposition"] in {"solved", "disproved"}:
                root = Path(request["workspace"])
                evidence = (root / output.get("evidence", "")).resolve(strict=True)
                if not evidence.is_relative_to((root / "attempts").resolve()) or not evidence.is_file():
                    raise ValueError("Expected a proof artifact inside attempts.")
            atomic_json(response, output)
        output = json.loads(response.read_text(encoding="utf-8"))
        disposition = output["disposition"]
        outcome = disposition if disposition in {"solved", "disproved"} else None
        record = coordinator.result(card["id"], output["action"], route=output["route"],
                                    actual_status="paused" if disposition == "release" else "working",
                                    outcome=outcome, evidence=output.get("evidence"),
                                    next_action=output["next_action"],
                                    expected_owner=args.worker, expected_rounds=card["rounds"])
        print(f"{record['id']} {record['status']} {record['next_action']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", required=True, type=Path)
    parser.add_argument("--upstream", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--worker", required=True)
    parser.add_argument("--refresh-every", type=int, default=8,
                        help="refresh the pinned candidate pool after this many worker turns")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--turns", type=int, default=1)
    group.add_argument("--continuous", action="store_true")
    parser.add_argument("command", nargs=argparse.REMAINDER, help="local worker executable and arguments")
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command or min(args.turns, args.refresh_every) < 1:
        parser.error("Provide a worker command and positive turn and refresh counts.")
    completed = 0
    while args.continuous or completed < args.turns:
        if completed % args.refresh_every == 0:
            Coordinator(args.state).sync(str(args.upstream.resolve()))
        run_turn(args, command)
        completed += 1


if __name__ == "__main__":
    try:
        main()
    except (CoordinatorError, ValueError, OSError, RuntimeError) as exc:
        sys.exit(str(exc))
