"""Rebuild the README portfolio table from the live checkpoint without touching the research notes."""

import argparse
import json
from pathlib import Path
import importlib.util
import sys


ROOT = Path(__file__).resolve().parents[1]
START = "<!-- portfolio:begin -->"
END = "<!-- portfolio:end -->"


def _load_state(path):
    coordinator_path = Path(__file__).with_name("coordinator.py")
    spec = importlib.util.spec_from_file_location("dashboard_coordinator", coordinator_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load coordinator: {coordinator_path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.load_state(path)


def cell(value):
    return str(value).replace("|", "\\|").replace("\n", " ")


def _load_display_index(root):
    path = root / "engine" / "display.json"
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    return data if isinstance(data, dict) else {}


def _lean_paths(attempt, entry, root):
    listed = entry.get("lean_files") if isinstance(entry, dict) else None
    paths = listed if isinstance(listed, list) else []
    found = []
    for item in paths:
        if not isinstance(item, str):
            continue
        candidate = (root / item).resolve()
        try:
            rel = candidate.relative_to(root.resolve()).as_posix()
        except ValueError:
            continue
        if candidate.is_file() and candidate.suffix == ".lean":
            found.append(rel)
    if not found:
        attempt_dir = root / "attempts" / str(attempt["id"])
        if attempt_dir.is_dir():
            found = [p.relative_to(root).as_posix() for p in sorted(attempt_dir.rglob("*.lean"))]
    if not found:
        evidence = attempt.get("evidence_ref")
        if isinstance(evidence, str) and evidence.endswith(".lean"):
            candidate = (root / evidence).resolve()
            try:
                rel = candidate.relative_to(root.resolve()).as_posix()
                if candidate.is_file():
                    found.append(rel)
            except ValueError:
                pass
    return found


def _file_cell(paths):
    if not paths:
        return "尚未登记 Lean 文件"
    return "<br>".join(f"[{cell(Path(path).name)}]({path})" for path in paths)


def dashboard(portfolio, root):
    display = _load_display_index(root)
    shortlist_used = any(card.get("draw", {}).get("draw_protocol") == "gacha-draw-v1.1-three-candidates"
                         for card in portfolio["attempts"].values())
    version = "1.1" if shortlist_used else str(portfolio["version"])
    heading = f"框架 V1.2 · 抽签规则 V{version}" if portfolio.get("referee_policy") else f"V{version}"
    schedule = (
        "按用户指令暂停，恢复位置及原工作席见暂停记录。"
        if portfolio.get("pause_checkpoint", {}).get("status") == "paused"
        else f"难题席位上限 {min(2, portfolio['parallelism'] // 3)}，其中一个是 FibonacciPrimes 常驻席。"
    )
    rows = [
        f"{heading} · 调度记录 {portfolio['round']} · 研究并发上限 {portfolio['parallelism']} · {schedule}",
        "",
        "| 题目 | 方向 | 已证结论与证据范围 | Lean 文件 | 分档 | 状态 | 原创性分级 | 负责人 | 下一动作 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for attempt in sorted(portfolio["attempts"].values(), key=lambda x: (x["tier"], x["name"])):
        dossier = Path("attempts") / attempt["id"] / "REPORT.md"
        entry = display.get(attempt["id"], {})
        direction = entry.get("direction") or ("本轮工作方向（待核验）：" + attempt.get("next_action", ""))
        conclusion = entry.get("conclusion") or (
            f"暂无静态报告索引；数学状态为 {attempt.get('validation_status', '未记录')}，尚未核实原题结论。"
        )
        lean_files = _lean_paths(attempt, entry, root)
        label = cell(attempt["id"])
        if (root / dossier).is_file():
            label = f"[{label}]({dossier.as_posix()})"
        rows.append("| " + " | ".join([
            label, cell(direction), cell(conclusion), _file_cell(lean_files),
            cell(attempt["tier"]), cell(attempt["validation_status"]),
            cell(attempt.get("originality_grade") or ("待独立复审" if attempt.get("status") == "pending_review" else "—")),
            cell(attempt.get("owner") or ("已归档" if attempt.get("audit_status") == "accepted" else "待分配")), cell(attempt.get("next_action", "")),
        ]) + " |")
    return "\n".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve()
    state = _load_state(root / "state/PORTFOLIO.json")
    readme = root / "README.md"
    before = readme.read_text(encoding="utf-8")
    if before.count(START) != 1 or before.count(END) != 1:
        sys.exit("README needs exactly one pair of portfolio markers.")
    head, _, tail = before.partition(START)
    _, _, tail = tail.partition(END)
    after = head + START + "\n\n" + dashboard(state, root) + "\n\n" + END + tail
    if before != after:
        if args.check:
            sys.exit("README portfolio does not match state/PORTFOLIO.json")
        readme.write_text(after, encoding="utf-8")


if __name__ == "__main__":
    main()
