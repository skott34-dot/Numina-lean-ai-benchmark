#!/usr/bin/env python3
"""Integrity checks for the Stage 0 receipt. Run: python3 test_receipt.py"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
receipt = json.loads((ROOT / "results/stage0-receipt.json").read_text())
rows = [json.loads(l) for l in (ROOT / "benchmark/theorems.jsonl").read_text().splitlines()]

assert receipt["data"]["n_examples"] == 277, "corpus must be the verified 277"
assert len(rows) == 277
assert sum(receipt["data"]["class_counts"].values()) == 277
splits = {}
for r in rows:
    splits.setdefault(r["split"], set()).add(r["id"])
assert not (splits["train"] & splits["val"])
assert not (splits["train"] & splits["test"])
assert not (splits["val"] & splits["test"])
assert (len(splits["train"]), len(splits["val"]), len(splits["test"])) == (179, 44, 54)
# v0.1.1: identical statements grouped into one split, hashes present.
by_hash = {}
for r in rows:
    assert r["fully_qualified_name"] and r["statement_sha256"] and r["source_file"]
    by_hash.setdefault(r["statement_sha256"], set()).add(r["split"])
assert all(len(v) == 1 for v in by_hash.values()), "identical statement crosses splits"
assert len(by_hash) == 260

main = receipt["main_model"]["test"]
maj = receipt["majority_baseline_test"]
for m in (main, maj):
    for k in ("accuracy", "top3_accuracy", "macro_f1"):
        assert 0.0 <= m[k] <= 1.0, (k, m[k])
assert main["accuracy"] > maj["accuracy"], "model must beat majority baseline"
assert main["top3_accuracy"] >= main["accuracy"]
assert receipt["compute"]["cost_usd"] == 0
assert "No LLM training" in receipt["what_was_not_trained"]
assert "Samuel J. Kott" in receipt["attribution"]
names = [v["variant"] for v in receipt["ablations_test"]]
assert any("leakage" in n for n in names), "leakage ablation must be present"
print("test_receipt: all checks pass",
      f"(main acc {main['accuracy']}, top3 {main['top3_accuracy']},",
      f"macro-F1 {main['macro_f1']}, majority {maj['accuracy']})")
