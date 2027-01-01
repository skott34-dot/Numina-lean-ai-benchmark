# Benchmark card

277 machine-checked Lean theorem declarations (272 auth-model, Lean 4.35.0; 5 sightline, Lean 4.36.0; core Lean only, no Mathlib dependency). Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs.

## Records

`benchmark/theorems.jsonl` has one record per declaration: id, module, name, fully qualified Lean name, statement, statement SHA-256, first-move label, split, difficulty, external dependencies, source file, and source SHA-256 (hash of the record's own source file). `docs/theorem-inventory.csv` is the same 277 theorems as a generated inventory. Regenerate both with `python3 python/generate_benchmark.py`; check them with `python3 python/validate_benchmark.py`.

## Labels and difficulty

First-move label is the first tactic of the proof body (`by <tactic>`), or `term` for term proofs; rare tactics fold into `other`. Kept labels: term, have, decide, rw, induction, calc, simp, apply, other. Difficulty is assigned by module: hard (EdwardsAssoc, EdwardsAssocProof, EdwardsClosure), advanced (Ed25519Curve, ModPField, PolyNorm, PolyNorm7, PowModBin, PowModBinGen), intermediate (Basic, Calibration, FRES25519, PrimalityWitness). The `dependencies` field lists external dependencies only (Lean core for all 277); internal theorem-to-theorem dependencies are not documented.

## Splits and leakage controls

Train 179, validation 44, test 54, seed 42. Splits are grouped by statement SHA-256: the corpus has 260 unique statement texts (17 duplicated across modules, mostly PolyNorm versus PolyNorm7), and identical statement text is always in a single split, so 0 identical statements cross train/val/test. Theorem names remain in the dataset records and are removed from classifier input features, because names encode proof strategy. Proof bodies are never features.

## Stage 0 result (v0.1.1 grouped splits)

Small MLP, 528,137 parameters, statement text only. Held-out accuracy 0.667, top-3 0.852, macro-F1 0.600, majority baseline 0.352. Unseen-module holdout (PrimalityWitness plus Calibration) accuracy 0.021. Full receipt: `results/stage0-receipt.json`. This is first-move classification, not LLM training, fine-tuning, or proof generation. Numina owns 0 LLMs.

## v0.1.1 correction

Jan 1, 2027 audit found the v0.1.0 dataset had wrong `source_sha256` values on 250 of 277 records and 12 identical statements crossing split boundaries, leaking into the Stage 0 evaluation. All 277 theorems were matched to source declarations, build-verified, and axiom-checked with no sorryAx; proof validity and count stand. v0.1.1 corrects the hashes, adds fully qualified names, statement hashes, source files, the generated inventory, and a validator, groups the splits, and reruns Stage 0. The v0.1.0 tag and its metrics are left as published and superseded, not moved.

## Evaluation

Evaluate with pass@k, compile rate, sorryAx rate, repair success, token cost, latency. Statement hash pinning required so models cannot change the goal.
