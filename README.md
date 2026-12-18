# Numina Lean AI Benchmark

277 machine-checked Lean theorem declarations, a Python dataset and database layer, and an automated proof-search loop that verifies generated tactics with the Lean compiler and logs success and failure traces.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs.

## What is here

- `lean/auth-model/` 272 theorems, Lean 4.35.0, core Lean only, no Mathlib dependency.
- `lean/sightline/` 5 theorems, Lean 4.36.0, core Lean only.
- `benchmark/theorems.jsonl` 277 records with module, statement, first proof move, difficulty tier, dependencies, split, and source hash.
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

Small MLP classifier, 528,137 parameters, predicts first proof move from statement alone. Train 179, validation 44, test 54, theorem names removed. Held-out accuracy 0.722, top-3 0.926, macro-F1 0.688, majority baseline 0.352. Unseen-module holdout accuracy 0.042. This is not LLM training, fine-tuning, or proof generation. Numina owns 0 LLMs.

## Honest limits

Lean experience less than one year. No production security, full Ed25519 verification, primality of p or L, Sightline probability formalization, FIPS validation, CNSA 2.0 compliance, contract, award, revenue, clearance, fielded system, or endorsement is claimed. Edwards closure and associativity hold under explicit denominator-inverse hypotheses. Two Edwards files contain generated proof terms with very long lines; machine-checked, not idiomatic Mathlib style.

License: MIT. See LICENSE and CITATION.cff.
