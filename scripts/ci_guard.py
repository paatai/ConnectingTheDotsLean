#!/usr/bin/env python3
"""Fail the build if sorry, admit, native_decide, or a nonstandard axiom appears.

The kernel reports come from `scripts/CheckProject.lean` and `scripts/PrintAxioms.lean`.
A source scan covers Lean files that are not imported by those scripts.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

TOKEN_RE = re.compile(r"\b(sorry|admit|native_decide)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = (
    "ConnectingTheDots.theorem_II_1_1",
    "ConnectingTheDots.theorem_II_1_1_limsup",
    "ConnectingTheDots.theorem_II_1_1_limsup'",
    "ConnectingTheDots.partI_theorem",
    "ConnectingTheDots.partI_D_isLittleO",
    "ConnectingTheDots.DE_eq_D",
)
AXIOM_LINE_RE = re.compile(r"'(.*)' depends on axioms: \[([^\]]*)\]")


def strip_lean_comments(src: str) -> str:
    """Drop `--` and nested `/- -/` comments. Keep newlines so reports stay near the source line."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if src.startswith("--", i):
            nl = src.find("\n", i)
            if nl < 0:
                break
            i = nl
            continue
        if src[i] == '"':
            out.append(src[i])
            i += 1
            while i < n:
                out.append(src[i])
                if src[i] == "\\":
                    i += 1
                    if i < n:
                        out.append(src[i])
                        i += 1
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def lean_files() -> list[Path]:
    files = [ROOT / "ConnectingTheDots.lean"]
    files.extend(sorted((ROOT / "ConnectingTheDots").glob("*.lean")))
    files.extend(sorted((ROOT / "scripts").glob("*.lean")))
    return [path for path in files if path.is_file()]


def check_sources() -> None:
    failures: list[str] = []
    files = lean_files()
    for path in files:
        stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            match = TOKEN_RE.search(line)
            if match:
                rel = path.relative_to(ROOT)
                failures.append(f"{rel}:{lineno}: forbidden token {match.group(1)}")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        raise SystemExit(1)
    print(f"source scan ok ({len(files)} files)")


def require_empty(text: str, label: str) -> None:
    if re.search(rf"{re.escape(label)}: #?\[\]", text) is None:
        raise SystemExit(f"CI check failed: missing empty report `{label}`\n{text}")


def check_logs(check_log: Path, axioms_log: Path) -> None:
    check = check_log.read_text(encoding="utf-8", errors="replace")
    axioms = axioms_log.read_text(encoding="utf-8", errors="replace")
    require_empty(check, "axioms declared in the project")
    require_empty(check, "constants depending on sorryAx")
    require_empty(check, "nonstandard axioms")
    count = re.search(r"checked (\d+) constants", check)
    if count is None or int(count.group(1)) == 0:
        raise SystemExit(f"CI check failed: CheckProject reported no constants\n{check}")
    found: dict[str, set[str]] = {}
    for name, group in AXIOM_LINE_RE.findall(axioms):
        names = {item.strip() for item in group.split(",") if item.strip()}
        extra = names - ALLOWED
        if extra:
            raise SystemExit(f"CI check failed: {name} depends on {sorted(extra)}")
        found[name] = names
    missing = [name for name in EXPECTED if name not in found]
    if missing:
        raise SystemExit(f"CI check failed: missing #print axioms for {missing}\n{axioms}")
    print(f"axiom check ok: {count.group(1)} constants, {len(EXPECTED)} theorems")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="scan Lean sources for forbidden tokens")
    parser.add_argument("--check-log", type=Path, help="log from scripts/CheckProject.lean")
    parser.add_argument("--axioms-log", type=Path, help="log from scripts/PrintAxioms.lean")
    args = parser.parse_args()
    if not args.sources and not (args.check_log and args.axioms_log):
        parser.error("pass --sources and/or both --check-log and --axioms-log")
    if args.sources:
        check_sources()
    if args.check_log or args.axioms_log:
        if not (args.check_log and args.axioms_log):
            parser.error("--check-log and --axioms-log are required together")
        check_logs(args.check_log, args.axioms_log)


if __name__ == "__main__":
    main()
