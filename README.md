# Numina Lean AI Benchmark

277 machine-checked Lean theorem declarations, a Python dataset and database layer, and an automated proof-search loop that verifies generated tactics with the Lean compiler and logs success and failure traces.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs.

## What is here

- `lean/auth-model/` 272 theorems, Lean 4.35.0, core Lean only, no Mathlib dependency.
- `lean/sightline/` 5 theorems, Lean 4.36.0, core Lean only.
- `benchmark/theorems.jsonl` 277 records with module, fully qualified name, statement, statement SHA-256, first proof move, difficulty tier, external dependencies, grouped split, source file, and source SHA-256.
- `docs/theorem-inventory.csv` generated 277-row inventory of every theorem.
- `python/generate_benchmark.py` regenerates the dataset and inventory from Lean source. `python/validate_benchmark.py` fails on any count, declaration, statement, hash, inventory, or split-grouping mismatch.
- `python/leanproofdb/` SQLite schema, database layer, CLI, and proof-search loop: statement in, model tactics out, Lean compiler verifies, traces logged.
- `python/train_eval.py` Stage 0 first-move classifier training and evaluation.
- `results/stage0-receipt.json` held-out metrics and limits.

## Build

```sh
cd lean/auth-model && lake build
cd ../sightline && lake build
```

December 18, 2026 receipts: auth-model build completed successfully, 15 jobs, Lean 4.35.0. Sightline build completed successfully, 4 jobs, Lean 4.36.0. Selected axiom checks showed no sorryAx.

## Stage 0 result

Small MLP classifier, 528,137 parameters, predicts first proof move from statement alone. Train 179, validation 44, test 54, theorem names removed from classifier input. Splits are grouped by statement SHA-256: 260 unique statements, identical statement text never crosses splits. Held-out accuracy 0.667, top-3 0.852, macro-F1 0.600, majority baseline 0.352. Unseen-module holdout accuracy 0.021. This is not LLM training, fine-tuning, or proof generation. Numina owns 0 LLMs.

v0.1.1 correction (Jan 1, 2027): the v0.1.0 dataset had wrong `source_sha256` on 250 of 277 records and 12 identical statements crossing split boundaries. Proofs and the 277 count were validated; metadata hashes and split grouping are corrected here and Stage 0 was rerun on the grouped splits. Earlier v0.1.0 metrics (accuracy 0.722) were measured on the leaky splits and are superseded. The v0.1.0 tag is unchanged.

## Honest limits

Lean experience less than one year. No production security, full Ed25519 verification, primality of p or L, Sightline probability formalization, FIPS validation, CNSA 2.0 compliance, contract, award, revenue, clearance, fielded system, or endorsement is claimed. Edwards closure and associativity hold under explicit denominator-inverse hypotheses. Two Edwards files contain generated proof terms with very long lines; machine-checked, not idiomatic Mathlib style.

License: MIT. See LICENSE and CITATION.cff.
