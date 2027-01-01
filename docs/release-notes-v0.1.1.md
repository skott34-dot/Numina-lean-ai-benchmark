# Numina Lean AI Benchmark v0.1.1 (draft, not published)

Correction release. The v0.1.0 tag is unchanged; do not move it.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs.

## What was wrong in v0.1.0

A Jan 1, 2027 audit of all 277 theorems found every declaration present, matched to Lean source, build-verified, and axiom-checked with no sorryAx. Two dataset defects stood:

- `source_sha256` was wrong on 250 of 277 records (hashes of other repo files, apparently shifted during generation).
- 12 identical statement texts crossed train/val/test boundaries (260 unique statements among 277 declarations), leaking into the statement-only Stage 0 classifier evaluation.

## What v0.1.1 fixes

- Regenerated `benchmark/theorems.jsonl` from Lean source with correct per-record `source_sha256`, plus `fully_qualified_name`, `statement_sha256`, and `source_file`.
- Added `docs/theorem-inventory.csv`, the generated 277-row inventory.
- Added `python/generate_benchmark.py` (regeneration) and `python/validate_benchmark.py` (fails on any count, declaration, statement, hash, inventory, or split-grouping mismatch).
- Grouped splits by statement SHA-256, train 179 / validation 44 / test 54, seed 42, 0 identical statements across splits.
- Documented first-move labeling, module difficulty tiers, and external-only dependencies in the benchmark card.
- Reran Stage 0 on the grouped splits. `python/train_eval.py` now defaults to the in-repo Lean sources and the published grouped splits.

## Corrected Stage 0 result

Accuracy 0.667, top-3 0.852, macro-F1 0.600, majority baseline 0.352, unseen-module holdout 0.021. The v0.1.0 figures (accuracy 0.722, top-3 0.926, macro-F1 0.688) were measured on the leaky splits and are superseded.

## Honest limits

Lean experience less than one year. First-move classification only: no LLM training, fine-tuning, or proof generation. Numina owns 0 LLMs. No production security, FIPS validation, CNSA 2.0 compliance, contract, award, revenue, or endorsement is claimed.
