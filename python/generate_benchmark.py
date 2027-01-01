#!/usr/bin/env python3
"""Regenerate benchmark/theorems.jsonl and docs/theorem-inventory.csv from Lean source.

Deterministic, no network. Splits are grouped by statement_sha256 so identical
statement text never crosses train/val/test (v0.1.1 leakage fix). Source hashes
are the SHA-256 of the record's own source file (v0.1.1 provenance fix).

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator,
SK Consulting LLC dba Numina Labs.
"""
import collections
import csv
import hashlib
import json
import random
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SEED = 42
SPLIT_TARGETS = {"train": 179, "val": 44, "test": 54}
KEEP = ["term", "have", "decide", "rw", "induction", "calc", "simp", "apply"]
# Difficulty is assigned by module, as documented in docs/benchmark-card.md.
DIFFICULTY = {
    "Basic": "intermediate", "Calibration": "intermediate",
    "FRES25519": "intermediate", "PrimalityWitness": "intermediate",
    "Ed25519Curve": "advanced", "ModPField": "advanced",
    "PolyNorm": "advanced", "PolyNorm7": "advanced",
    "PowModBin": "advanced", "PowModBinGen": "advanced",
    "EdwardsAssoc": "hard", "EdwardsAssocProof": "hard",
    "EdwardsClosure": "hard",
}
SOURCE_DIRS = [ROOT / "lean/auth-model/NuminaAuth", ROOT / "lean/sightline/Sightline"]
DECL = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", re.M)
FIRST_TACTIC = re.compile(r":=\s*by\s*\n?\s*([A-Za-z_][A-Za-z0-9_]*)")
NAMESPACE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)\s*$", re.M)
END_NS = re.compile(r"^end\s+([A-Za-z0-9_.']+)\s*$", re.M)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def clean_source(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def namespace_at(clean: str, pos: int) -> str:
    """Namespace stack in effect at offset pos (handles nested namespaces)."""
    stack = []
    events = []
    for m in NAMESPACE.finditer(clean):
        events.append((m.start(), "open", m.group(1)))
    for m in END_NS.finditer(clean):
        events.append((m.start(), "close", m.group(1)))
    for start, kind, name in sorted(events):
        if start >= pos:
            break
        if kind == "open":
            stack.append(name)
        elif stack and (stack[-1] == name or ".".join(stack) == name):
            # `end ModP` closes inner, `end ModPField` closes outer.
            while stack and ".".join(stack) != name and stack[-1] != name:
                stack.pop()
            if stack:
                stack.pop()
    return ".".join(stack)


def extract_records():
    records = []
    for src_dir in SOURCE_DIRS:
        for path in sorted(src_dir.glob("*.lean")):
            raw = path.read_bytes()
            source_sha = sha256_bytes(raw)
            clean = clean_source(raw.decode("utf-8", errors="ignore"))
            matches = list(DECL.finditer(clean))
            for i, m in enumerate(matches):
                end = matches[i + 1].start() if i + 1 < len(matches) else len(clean)
                seg = clean[m.start():end]
                name = m.group(1)
                tactic = FIRST_TACTIC.search(seg)
                if tactic:
                    label = tactic.group(1)
                    statement = seg[:tactic.start()]
                elif ":=" in seg:
                    label = "term"
                    statement = seg[:seg.index(":=")]
                else:
                    continue
                if label not in KEEP:
                    label = "other"
                statement = " ".join(statement.split())
                ns = namespace_at(clean, m.start())
                fq = f"{ns}.{name}" if ns else name
                records.append({
                    "id": f"{path.stem}.{name}",
                    "module": path.stem,
                    "name": name,
                    "fully_qualified_name": fq,
                    "statement": statement,
                    "statement_sha256": sha256_bytes(statement.encode("utf-8")),
                    "label": label,
                    "difficulty": DIFFICULTY[path.stem],
                    "dependencies": ["Lean core"],
                    "source_file": str(path.relative_to(ROOT)),
                    "source_sha256": source_sha,
                })
    return records


def grouped_split(records):
    """Assign each statement-hash group to one split, exact target sizes,
    label proportions kept close to corpus proportions. Deterministic."""
    groups = collections.defaultdict(list)
    for r in records:
        groups[r["statement_sha256"]].append(r)
    group_list = [groups[k] for k in sorted(groups)]
    rng = random.Random(SEED)
    rng.shuffle(group_list)
    labels = sorted({r["label"] for r in records})
    total_label = collections.Counter(r["label"] for r in records)
    n = len(records)
    ideal = {s: {lab: SPLIT_TARGETS[s] * total_label[lab] / n for lab in labels}
             for s in SPLIT_TARGETS}

    def cost(assign):
        c = 0.0
        for s in SPLIT_TARGETS:
            members = [r for g, a in zip(group_list, assign) if a == s for r in g]
            c += 100.0 * (len(members) - SPLIT_TARGETS[s]) ** 2
            cnt = collections.Counter(r["label"] for r in members)
            for lab in labels:
                c += (cnt[lab] - ideal[s][lab]) ** 2
        return c

    # Greedy seed assignment by largest remaining capacity share.
    assign = []
    remaining = dict(SPLIT_TARGETS)
    for g in group_list:
        s = max(SPLIT_TARGETS, key=lambda s: remaining[s] / SPLIT_TARGETS[s])
        assign.append(s)
        remaining[s] -= len(g)
    # Deterministic hill climbing: single-group moves and pairwise swaps.
    splits = list(SPLIT_TARGETS)
    improved = True
    while improved:
        improved = False
        base = cost(assign)
        for i in range(len(group_list)):
            for s in splits:
                if assign[i] == s:
                    continue
                old = assign[i]
                assign[i] = s
                if cost(assign) < base - 1e-9:
                    base = cost(assign)
                    improved = True
                else:
                    assign[i] = old
        for i in range(len(group_list)):
            for j in range(i + 1, len(group_list)):
                if assign[i] == assign[j]:
                    continue
                assign[i], assign[j] = assign[j], assign[i]
                if cost(assign) < base - 1e-9:
                    base = cost(assign)
                    improved = True
                else:
                    assign[i], assign[j] = assign[j], assign[i]
    counts = collections.Counter()
    for g, s in zip(group_list, assign):
        counts[s] += len(g)
        for r in g:
            r["split"] = s
    assert dict(counts) == SPLIT_TARGETS, f"split counts {dict(counts)} != {SPLIT_TARGETS}"
    return records


def ordered(r):
    return {
        "id": r["id"], "module": r["module"], "name": r["name"],
        "fully_qualified_name": r["fully_qualified_name"],
        "statement": r["statement"], "statement_sha256": r["statement_sha256"],
        "label": r["label"], "split": r["split"], "difficulty": r["difficulty"],
        "dependencies": r["dependencies"], "source_file": r["source_file"],
        "source_sha256": r["source_sha256"],
    }


def main():
    records = grouped_split(extract_records())
    assert len(records) == 277, len(records)
    out = ROOT / "benchmark/theorems.jsonl"
    with open(out, "w", encoding="utf-8") as f:
        for r in records:
            f.write(json.dumps(ordered(r), ensure_ascii=False) + "\n")
    inv = ROOT / "docs/theorem-inventory.csv"
    fields = ["id", "module", "name", "fully_qualified_name", "split",
              "difficulty", "label", "statement", "statement_sha256",
              "source_file", "source_sha256", "external_dependencies"]
    with open(inv, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for r in records:
            row = {k: r[k] for k in fields if k in r}
            row["external_dependencies"] = ";".join(r["dependencies"])
            w.writerow(row)
    print(f"wrote {out} ({len(records)} records)")
    print(f"wrote {inv}")
    print("splits", dict(collections.Counter(r['split'] for r in records)))
    print("unique statements", len({r['statement_sha256'] for r in records}))


if __name__ == "__main__":
    main()
