# Numina Lean AI Benchmark

277 machine-checked Lean theorem declarations, a Python dataset and database layer, and an automated proof-search loop that verifies generated tactics with the Lean compiler and logs success and failure traces.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs.

## Quickstart

Validate the dataset against the Lean source. Python 3.11 or newer, no
third-party packages needed for this step:

```sh
git clone https://github.com/skott34-dot/Numina-lean-ai-benchmark.git
cd Numina-lean-ai-benchmark
python3 python/validate_benchmark.py
python3 python/check_lean_sources.py
python3 python/test_receipt.py
```

Expected output:

```text
validate_benchmark: PASS (277 records, 260 unique statements, splits {'train': 179, 'val': 44, 'test': 54}, 0 cross-split identical statements, all hashes match source)
check_lean_sources: PASS (... Lean files, no sorry, admit, or axiom declarations outside comments)
test_receipt: all checks pass (main acc 0.6667, top3 0.8519, macro-F1 0.5998, majority 0.3519)
```

Build both Lean projects. This needs [elan](https://github.com/leanprover/elan);
each project pins its own toolchain in `lean-toolchain`, and elan installs it
on first use:

```sh
cd lean/auth-model && lake build
cd ../sightline && lake build
```

Rerun the Stage 0 classifier. This step needs NumPy:

```sh
python3 -m pip install numpy
python3 python/train_eval.py --out /tmp/numina-stage0-rerun
```

The rerun prints the split sizes and test metrics and writes `receipt.json`
and `dataset.jsonl` to the output directory. Headline grouped-split result:
accuracy 0.667, top-3 0.852, macro-F1 0.600, majority baseline 0.352.
Unseen-module holdout accuracy is 0.021, printed in the same output. Treat
both numbers together: the model does not generalize to unseen modules.

## What is here

- `lean/auth-model/` 272 theorems, Lean 4.35.0, core Lean only, no Mathlib dependency.
- `lean/sightline/` 5 theorems, Lean 4.36.0, core Lean only.
- `benchmark/theorems.jsonl` 277 records with module, fully qualified name, statement, statement SHA-256, first proof move, difficulty tier, external dependencies, grouped split, source file, and source SHA-256.
- `docs/theorem-inventory.csv` generated 277-row inventory of every theorem.
- `python/generate_benchmark.py` regenerates the dataset and inventory from Lean source. `python/validate_benchmark.py` fails on any count, declaration, statement, hash, inventory, or split-grouping mismatch. `python/check_lean_sources.py` fails on `sorry`, `admit`, or an `axiom` declaration outside comments.
- `python/leanproofdb/` SQLite schema, database layer, CLI, and proof-search loop: statement in, model tactics out, Lean compiler verifies, traces logged.
- `python/train_eval.py` Stage 0 first-move classifier training and evaluation.
- `results/stage0-receipt.json` held-out metrics and limits.
- `.github/workflows/ci.yml` runs the validator, source check, receipt test, Python compile, and both Lake builds on every push to `main` and every pull request.

## Examples

One benchmark record from `benchmark/theorems.jsonl`, hashes shortened here
for readability; the file carries full SHA-256 values:

```json
{
  "id": "Basic.accept_iff",
  "module": "Basic",
  "name": "accept_iff",
  "fully_qualified_name": "NuminaAuth.accept_iff",
  "statement": "theorem accept_iff (k : Checks) : accept k = true ↔ authentic k = true ∧ fresh k = true",
  "statement_sha256": "2852fd7f...",
  "label": "simp",
  "split": "train",
  "difficulty": "intermediate",
  "dependencies": ["Lean core"],
  "source_file": "lean/auth-model/NuminaAuth/Basic.lean",
  "source_sha256": "f169a67d..."
}
```

The same theorem as one row of `docs/theorem-inventory.csv`:

```csv
id,module,name,fully_qualified_name,split,difficulty,label,statement,statement_sha256,source_file,source_sha256,external_dependencies
Basic.accept_iff,Basic,accept_iff,NuminaAuth.accept_iff,train,intermediate,simp,theorem accept_iff (k : Checks) : accept k = true ↔ authentic k = true ∧ fresh k = true,2852fd7f...,lean/auth-model/NuminaAuth/Basic.lean,f169a67d...,Lean core
```

A proof-search attempt trace has this shape. This is an illustrative record
of the fields `python/leanproofdb/proof_search.py` logs per attempt, not a
claimed solve:

```json
{
  "attempt_id": "stage1-baseline-<run>-<theorem>-0",
  "statement_sha256": "<hash of the pinned statement>",
  "prompt_sha256": "<hash of the exact prompt>",
  "proof_text": "by decide",
  "reward": 1.0,
  "compile": {"compiled": true, "exit_code": 0, "error_class": null},
  "axioms": []
}
```

Reward is 1.0 only when the pinned statement plus generated proof compiles
and `#print axioms` shows no `sorryAx`. A `sorry` or `admit` in generated
output is rejected before compilation and scores 0.

## Build

```sh
cd lean/auth-model && lake build
cd ../sightline && lake build
```

December 18, 2026 receipts: auth-model build completed successfully, 15 jobs, Lean 4.35.0. Sightline build completed successfully, 4 jobs, Lean 4.36.0. Selected axiom checks showed no sorryAx. Jan 1, 2027: all 277 theorems axiom-checked, `sorryAx` 0 of 277.

## Stage 0 result

Small MLP classifier, 528,137 parameters, predicts first proof move from statement alone. Train 179, validation 44, test 54, theorem names removed from classifier input. Splits are grouped by statement SHA-256: 260 unique statements, identical statement text never crosses splits. Held-out accuracy 0.667, top-3 0.852, macro-F1 0.600, majority baseline 0.352. Unseen-module holdout accuracy 0.021. This is not LLM training, fine-tuning, or proof generation. Numina owns 0 LLMs.

v0.1.1 correction (Jan 1, 2027): the v0.1.0 dataset had wrong `source_sha256` on 250 of 277 records and 12 identical statements crossing split boundaries. Proofs and the 277 count were validated; metadata hashes and split grouping are corrected here and Stage 0 was rerun on the grouped splits. Earlier v0.1.0 metrics (accuracy 0.722) were measured on the leaky splits and are superseded. The v0.1.0 tag is unchanged.

## Troubleshooting

- `lake: command not found`: install elan, then open a new shell so
  `~/.elan/bin` is on `PATH`. Run `lake build` inside `lean/auth-model` or
  `lean/sightline`, not at the repository root; there is no root Lake project.
- Wrong Lean version: do not override the toolchain. Each project pins its
  version in `lean-toolchain` (auth-model v4.35.0, sightline v4.36.0) and
  elan selects it per directory. Check with `lean --version` inside the
  project directory.
- `ModuleNotFoundError: No module named 'numpy'`: only
  `python/train_eval.py` needs NumPy. The validator, source check, and
  receipt test are standard library only.
- Validator hash mismatch after editing Lean source: the dataset is
  generated. Run `python3 python/generate_benchmark.py`, review the diff to
  `benchmark/theorems.jsonl` and `docs/theorem-inventory.csv`, then rerun
  `python3 python/validate_benchmark.py`. Never hand-edit hashes.
- Python version: use Python 3.11 or newer. Check with `python3 --version`.

## Honest limits

Lean experience less than one year. No production security, full Ed25519 verification, primality of p or L, Sightline probability formalization, FIPS validation, CNSA 2.0 compliance, contract, award, revenue, clearance, fielded system, or endorsement is claimed. Edwards closure and associativity hold under explicit denominator-inverse hypotheses. Two Edwards files contain generated proof terms with very long lines; machine-checked, not idiomatic Mathlib style.

License: MIT. See LICENSE and CITATION.cff.
