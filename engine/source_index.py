"""Freeze the declaration and containing Git blob for every portfolio attempt."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from coordinator import atomic_json, load_state
from scout import scan


def build_index(portfolio, upstream):
    revision = portfolio["upstream_revision"]
    catalog = {(c["path"], c["name"]): c for c in scan(upstream)}
    cards = {}
    for identifier, row in sorted(portfolio["attempts"].items()):
        path = row["source"].get("path") or row.get("path")
        key = (path, row["name"])
        card = catalog.get(key)
        if not card or card["revision"] != revision or card["working_tree_dirty"]:
            raise ValueError(f"Missing, modified, or differently pinned declaration: {key}")
        blob = subprocess.check_output(
            ["git", "-C", str(upstream), "rev-parse", "--verify", f"{revision}:{path}"],
            text=True, encoding="utf-8"
        ).strip()
        header = card["declaration_header"]
        source = subprocess.check_output(["git", "-C", str(upstream), "cat-file", "blob", blob],
                                         text=True, encoding="utf-8")
        pattern = r"\s+".join(re.escape(token) for token in header.split())
        lines = source.splitlines(keepends=True)
        candidate = "".join(lines[card["line"] - 1:]).lstrip()
        match = re.match(pattern, candidate)
        if not header.strip() or match is None:
            raise ValueError(f"Extracted declaration header is not in the pinned blob: {key}")
        raw_header = re.sub(r"\s*:=\s*(by|sorry)$", "", match.group())
        cards[identifier] = {
            "source_name": row["name"], "path": path, "git_blob": blob, "line": card["line"],
            "declaration_header": raw_header, "question_value": card["question_value"],
            "answer_placeholder": card["answer_placeholder"],
        }
    return {"revision": revision, "attempts": cards}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, default=Path("state/PORTFOLIO.json"))
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    index = build_index(load_state(args.state), args.upstream.resolve())
    destination = args.state.with_name("SOURCES.json")
    if args.check:
        if json.loads(destination.read_text(encoding="utf-8")) != index:
            sys.exit("Source index differs from the recorded portfolio or pinned upstream.")
    else:
        atomic_json(destination, index)
    print(f"{len(index['attempts'])} complete headers matched pinned source blobs.")


if __name__ == "__main__":
    main()
