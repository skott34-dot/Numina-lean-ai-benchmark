#!/usr/bin/env python3
"""Fail if Lean sources use sorry, admit, or declare axioms.

Comments are stripped first, including nested block comments, so mentions in
documentation do not fail the check. This complements, and does not replace,
`lake build` plus `#print axioms` audits: a proof can still depend on the
standard Lean axioms (propext, Classical.choice, Quot.sound).

Run: python3 python/check_lean_sources.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"(?m)^\s*axiom\s+[A-Za-z_]"), "axiom declaration"),
]


def strip_comments(text: str) -> str:
    """Remove Lean line and nested block comments, preserving line breaks."""
    out = []
    i = 0
    depth = 0
    while i < len(text):
        pair = text[i : i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            if end == -1:
                break
            out.append(" " * (end - i))
            i = end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main() -> int:
    errors = []
    files = sorted((ROOT / "lean").rglob("*.lean"))
    if not files:
        print("check_lean_sources: FAIL (no Lean files found)")
        return 1
    for path in files:
        code = strip_comments(path.read_text(encoding="utf-8"))
        for pattern, label in FORBIDDEN:
            for match in pattern.finditer(code):
                line = code.count("\n", 0, match.start()) + 1
                errors.append(f"{path.relative_to(ROOT)}:{line}: forbidden {label}")
    if errors:
        print("check_lean_sources: FAIL")
        for error in errors:
            print(" -", error)
        return 1
    print(f"check_lean_sources: PASS ({len(files)} Lean files, "
          "no sorry, admit, or axiom declarations outside comments)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
