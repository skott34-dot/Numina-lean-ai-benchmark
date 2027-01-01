#!/usr/bin/env python3
"""Validate benchmark/theorems.jsonl and docs/theorem-inventory.csv against Lean source.

Fails (exit 1) on any count, declaration, statement, hash, inventory, or
split-grouping mismatch. Run: python3 python/validate_benchmark.py
"""
import collections
import csv
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate_benchmark import ROOT, SPLIT_TARGETS, extract_records


def main():
    errors = []
    rows = [json.loads(l) for l in
            (ROOT / "benchmark/theorems.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    source = {r["id"]: r for r in extract_records()}

    if len(rows) != 277:
        errors.append(f"record count {len(rows)} != 277")
    if len({r['id'] for r in rows}) != len(rows):
        errors.append("duplicate ids")
    if len({r['fully_qualified_name'] for r in rows}) != len(rows):
        errors.append("duplicate fully_qualified_name values")
    if set(source) != {r['id'] for r in rows}:
        errors.append("ids do not match Lean declarations in source")

    for r in rows:
        s = source.get(r["id"])
        if s is None:
            continue
        for k in ("module", "name", "fully_qualified_name", "statement",
                  "statement_sha256", "label", "difficulty", "source_file",
                  "source_sha256"):
            if r.get(k) != s[k]:
                errors.append(f"{r['id']}: {k} mismatch")
        if r["statement_sha256"] != hashlib.sha256(r["statement"].encode()).hexdigest():
            errors.append(f"{r['id']}: statement_sha256 does not hash statement")
        src = ROOT / r["source_file"]
        if not src.exists() or hashlib.sha256(src.read_bytes()).hexdigest() != r["source_sha256"]:
            errors.append(f"{r['id']}: source_sha256 does not hash {r['source_file']}")

    counts = collections.Counter(r["split"] for r in rows)
    if dict(counts) != SPLIT_TARGETS:
        errors.append(f"split counts {dict(counts)} != {SPLIT_TARGETS}")
    by_hash = collections.defaultdict(set)
    for r in rows:
        by_hash[r["statement_sha256"]].add(r["split"])
    cross = [h for h, ss in by_hash.items() if len(ss) > 1]
    if cross:
        errors.append(f"{len(cross)} identical statements cross split boundaries")

    inv_path = ROOT / "docs/theorem-inventory.csv"
    if not inv_path.exists():
        errors.append("docs/theorem-inventory.csv missing")
    else:
        inv = list(csv.DictReader(open(inv_path, encoding="utf-8")))
        if len(inv) != len(rows) or {r['id'] for r in inv} != {r['id'] for r in rows}:
            errors.append("inventory ids do not match theorems.jsonl")
        by_id = {r["id"]: r for r in rows}
        for row in inv:
            r = by_id.get(row["id"])
            if r and any(row[k] != str(r[k]) for k in
                         ("module", "name", "fully_qualified_name", "split",
                          "difficulty", "label", "statement",
                          "statement_sha256", "source_file", "source_sha256")):
                errors.append(f"inventory row mismatch: {row['id']}")

    if errors:
        print("validate_benchmark: FAIL")
        for e in errors[:50]:
            print(" -", e)
        return 1
    print(f"validate_benchmark: PASS ({len(rows)} records, "
          f"{len(by_hash)} unique statements, splits {dict(counts)}, "
          "0 cross-split identical statements, all hashes match source)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
