"""Audit the staged research milestone, commit it, and optionally push the audited commit."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

PUBLIC = "https://github.com/yqz314159265-cyber/ai-math-paper-gacha"
ROOT = Path(__file__).resolve().parents[1]


def git(*args: str) -> str:
    return subprocess.check_output(
        ["git", *args], cwd=ROOT, text=True, encoding="utf-8"
    ).strip()


def staged_tree() -> str:
    if git("ls-files", "--others", "--exclude-standard") or git("diff", "--name-only"):
        raise ValueError("Stage the complete milestone first. Unstaged or untracked files remain.")
    return git("write-tree")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--subject", required=True, help="short description of the change")
    parser.add_argument("--date", required=True, help="research date, YYYY-MM-DD")
    parser.add_argument("--model", required=True)
    parser.add_argument("--status", required=True, action="append",
                        choices=["Partial", "Solved", "Disproved", "Blocked", "Under-Review", "Statement-Bug"])
    parser.add_argument("--push", action="store_true")
    args = parser.parse_args()
    from datetime import date

    date.fromisoformat(args.date)
    upstream = args.upstream.resolve(strict=True)
    if git("branch", "--show-current") != "main":
        raise ValueError("Expected the publication branch main.")
    if args.push:
        fetch = git("remote", "get-url", "--all", "origin").splitlines()
        push = git("remote", "get-url", "--push", "--all", "origin").splitlines()
        if any(urls not in ([PUBLIC], [PUBLIC + ".git"]) for urls in (fetch, push)):
            raise ValueError("origin must have the single designated public project as fetch and push destination.")
    tree = staged_tree()
    base = git("rev-parse", "HEAD")
    subprocess.run([sys.executable, str(ROOT / "engine" / "dashboard.py"), "--check"],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "engine" / "source_index.py"), "--upstream",
                    str(upstream), "--check"], cwd=ROOT, check=True)
    subprocess.run(
        [sys.executable, str(ROOT / "engine" / "audit.py"), "--upstream", str(upstream),
         "--manifest", "engine/claims.json"],
        cwd=ROOT, check=True,
    )
    gate_env = os.environ.copy()
    gate_env["GACHA_UPSTREAM"] = str(upstream)
    subprocess.run(
        [sys.executable, str(ROOT / "engine" / "referee_gate.py"), "--root", str(ROOT),
         "--verify-closures", "--verify-publication"], cwd=ROOT, env=gate_env, check=True,
    )
    if staged_tree() != tree or git("rev-parse", "HEAD") != base:
        raise RuntimeError("Work changed during verification. Audit the new tree.")
    if tree != git("rev-parse", "HEAD^{tree}"):
        title = f"[AI-Math-Gacha] {args.subject}"
        body = (
            "100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）"
            f"\nAgent: {args.model}\nDate: {args.date}\nVerification: {', '.join(args.status)}"
        )
        subprocess.run(["git", "commit", "-m", title, "-m", body], cwd=ROOT, check=True)
    commit = git("rev-parse", "HEAD")
    if git("rev-parse", f"{commit}^{{tree}}") != tree:
        raise RuntimeError("Committed tree differs from the audited index.")
    if args.push:
        subprocess.run(["git", "push", "origin", f"{commit}:refs/heads/main"], cwd=ROOT, check=True)
        remote = git("ls-remote", "origin", "refs/heads/main").split()
        if not remote or remote[0] != commit:
            raise RuntimeError("Remote main does not match the audited commit.")
    print(f"{PUBLIC}/commit/{commit}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
