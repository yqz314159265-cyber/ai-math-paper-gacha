"""Dispatcher worker that tries both polarities of an existing, source-locked proposition."""

import json
from pathlib import Path
import subprocess
import sys


def main():
    request = json.load(sys.stdin)
    root = Path(request["workspace"])
    card = request["attempt"]
    manifest = json.loads((root / "engine/claims.json").read_text(encoding="utf-8"))
    locks = [claim for claim in manifest["claims"] if claim["source"]["name"] == card["name"]
             and claim["target"]["relation"] == "lock"]
    if len(locks) != 1:
        sys.exit("No unique proposition lock for this card; keep its current assignment for a source-aware prover.")
    target = locks[0]["target"]
    command = ["lake", "env", sys.executable, str(root / "engine/try_proof.py"),
               "--module", target["module"], "--target", target["name"],
               "--scratch", request["work_dir"]]
    run = subprocess.run(command, cwd=root, capture_output=True, text=True, encoding="utf-8")
    if run.returncode:
        sys.exit(run.stdout + run.stderr)
    path, summary = run.stdout.strip().splitlines()[-2:]
    trial = json.loads(summary)
    winner = next((r for r in trial["trials"] if r["status"] == "candidate"), None)
    if winner:
        action = f"Kernel tactics produced a {winner['polarity']} candidate for {target['name']}."
        next_action = "Review the witness, put it in the default Lake build, and run the source and axiom audit."
    else:
        states = ", ".join(r["polarity"] + "=" + r["status"] for r in trial["trials"])
        action = f"Bounded kernel search on {target['name']} returned {states}."
        next_action = "Inspect the last tactic goals and supply a constructive witness or a structural reduction."
    reply = {"attempt_id": card["id"], "action": action, "next_action": next_action,
             "route": "bounded Lean tactic search on both polarities", "disposition": "release",
             "trial_file": str(Path(path).relative_to(Path(request["work_dir"])))}
    print(json.dumps(reply, ensure_ascii=False))


if __name__ == "__main__":
    main()
