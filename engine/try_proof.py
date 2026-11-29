"""Try bounded kernel tactics on a locked local proposition, in both directions.

Run inside `lake env`. A successful trial is saved for independent source
correspondence and full repository audit; it does not change portfolio status.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
TACTICS = ("rfl", "decide", "omega", "norm_num", "simp_all", "grind", "aesop")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def probe_source(module: str, target: str, negative: bool) -> str:
    proposition = ("¬ " if negative else "") + target
    tactics = "\n".join("  | (" + tactic + "; done)" for tactic in TACTICS)
    return (
        f"import {module}\nimport Mathlib.Tactic\n\n"
        "namespace GachaTrial\n\nset_option maxHeartbeats 120000 in\n"
        f"theorem witness : {proposition} := by\n  first\n{tactics}\n\n"
        "#print axioms witness\n\nend GachaTrial\n"
    )


def checked_axioms(output: str) -> list[str]:
    if "'GachaTrial.witness' does not depend on any axioms" in output:
        return []
    report = re.search(r"'GachaTrial\.witness' depends on axioms:\s*\[([^\]]*)\]", output)
    if report is None:
        raise ValueError("Lean returned without an axiom report.")
    names = {part.strip() for part in report[1].split(",") if part.strip()}
    if names - ALLOWED:
        raise ValueError("Witness uses disallowed axioms: " + str(sorted(names - ALLOWED)))
    return sorted(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", required=True)
    parser.add_argument("--target", required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=45, help="wall time per polarity")
    args = parser.parse_args()
    if not all(NAME.fullmatch(item) for item in (args.module, args.target)) or args.seconds < 1:
        parser.error("Use qualified Lean identifiers and a positive time limit.")
    args.scratch.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="gacha-trial-", dir=args.scratch))
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, encoding="utf-8").strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if sys.platform == "win32" else "lean")
    interface = work / "Interface.lean"
    interface.write_text(f"import {args.module}\nimport Mathlib.Tactic\nexample : Prop := {args.target}\n",
                         encoding="utf-8")
    check = subprocess.run([str(lean), "-DautoImplicit=false", str(interface)],
                           capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=args.seconds)
    if check.returncode:
        (work / "interface.log").write_text(check.stdout + check.stderr, encoding="utf-8")
        sys.exit(f"Module or proposition failed to elaborate; diagnostics: {work / 'interface.log'}")
    records = []
    for sign in ("same", "negation"):
        path = work / ("Same.lean" if sign == "same" else "Negation.lean")
        path.write_text(probe_source(args.module, args.target, sign == "negation"), encoding="utf-8")
        try:
            trial = subprocess.run([str(lean), "-DautoImplicit=false", str(path)],
                                   capture_output=True, text=True, encoding="utf-8", errors="replace",
                                   timeout=args.seconds)
            out = trial.stdout + trial.stderr
            (work / f"{sign}.log").write_text(out, encoding="utf-8")
            record = {"polarity": sign, "status": "tactics_exhausted", "exit": trial.returncode}
            if trial.returncode == 0:
                record.update(status="candidate", axioms=checked_axioms(out))
            elif not any(message in out for message in ("Tactic", "tactic", "unsolved goals", "heartbeats")):
                sys.exit(f"Lean failed outside tactic search; diagnostics: {work / (sign + '.log')}")
        except subprocess.TimeoutExpired:
            record = {"polarity": sign, "status": "timeout"}
        records.append(record)
        if record["status"] == "candidate":
            break
    evidence = {"target": args.target, "module": args.module, "trials": records}
    manifest = work / "trials.json"
    manifest.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(manifest)
    print(json.dumps(evidence))
    return 0


if __name__ == "__main__":
    sys.exit(main())
