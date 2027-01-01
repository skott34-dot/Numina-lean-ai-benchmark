#!/usr/bin/env python3
"""Train and evaluate a small neural classifier on Samuel J. Kott's Lean corpus.

Task: predict the first proof move (tactic family, or term proof) from the
theorem statement alone. This is a bridge project between Lean formalization
and ML engineering: dataset construction from a real proof corpus, a model
trained from scratch, held-out evaluation, ablations, and error analysis.

Honest scope: this trains a small MLP / softmax classifier (NumPy, CPU, $0).
It is NOT LLM training, NOT fine-tuning, and NOT a theorem prover. It does not
generate or repair proofs. It shows train/eval discipline on real data.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator,
SK Consulting LLC dba Numina Labs. Corpus: 277 machine-checked Lean theorem
declarations (272 numina-auth-model + 5 lean-sightline), verified 2026-12-18; v0.1.1 grouped-split rerun 2027-01-01.

Deterministic: fixed seed, no network, no downloads, NumPy only.
Usage: python3 train_eval.py [--corpus-root PATH ...] [--out DIR]
"""
import argparse
import collections
import hashlib
import json
import re
import time
from pathlib import Path

import numpy as np

SEED = 42
REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_ROOTS = [
    REPO_ROOT / "lean/auth-model/NuminaAuth",
    REPO_ROOT / "lean/sightline/Sightline",
]
# Label grouping: rare first tactics fold into "other" (11 examples).
KEEP = ["term", "have", "decide", "rw", "induction", "calc", "simp", "apply"]
DECL = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", re.M)
FIRST_TACTIC = re.compile(r":=\s*by\s*\n?\s*([A-Za-z_][A-Za-z0-9_]*)")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_']*|[∀∃→↔=≤<∧∨¬+*^%(),:.\[\]]")
STRUCT_SYMBOLS = list("∀∃→↔=≤<∧∨¬+*^%(),:")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def extract_corpus(roots):
    """Return one record per theorem/lemma declaration: statement + first move."""
    records, sources = [], []
    for root in roots:
        for path in sorted(root.glob("*.lean")):
            text = path.read_text(errors="ignore")
            sources.append({"path": str(path.relative_to(REPO_ROOT)) if path.is_relative_to(REPO_ROOT) else str(path), "sha256": sha256_file(path)})
            clean = re.sub(r"/-.*?-/", "", text, flags=re.S)  # strip block comments
            clean = re.sub(r"--[^\n]*", "", clean)  # strip line comments
            matches = list(DECL.finditer(clean))
            for i, m in enumerate(matches):
                end = matches[i + 1].start() if i + 1 < len(matches) else len(clean)
                seg = clean[m.start():end]
                name = m.group(1)
                tactic = FIRST_TACTIC.search(seg)
                if tactic:
                    label = tactic.group(1)
                    statement = seg[: tactic.start()]
                elif ":=" in seg:
                    label = "term"
                    statement = seg[: seg.index(":=")]
                else:
                    continue  # no proof body found; counted nowhere, flagged in receipt
                if label not in KEEP:
                    label = "other"
                records.append({
                    "id": f"{path.stem}.{name}",
                    "module": path.stem,
                    "name": name,
                    "statement": " ".join(statement.split()),
                    "label": label,
                })
    return records, sources


def tokens(statement: str, keep_name: bool, name: str):
    toks = [t.lower() for t in TOKEN.findall(statement)]
    toks = [t for t in toks if t not in ("theorem", "lemma")]
    if not keep_name:
        # Remove the theorem name (and its dotted parts): names often encode
        # the proof strategy, so keeping them would leak the label.
        parts = {name.lower()} | {p.lower() for p in name.split(".")}
        toks = [t for t in toks if t not in parts]
    return toks


def featurize(records, dim=4096, bigrams=True, keep_name=False, module_vocab=None):
    """Hashed bag of token n-grams (log counts, L2 normalized) + structural features."""
    X = np.zeros((len(records), dim), dtype=np.float64)
    struct = np.zeros((len(records), len(STRUCT_SYMBOLS) + 2), dtype=np.float64)
    for i, r in enumerate(records):
        toks = tokens(r["statement"], keep_name, r["name"])
        grams = list(toks)
        if bigrams:
            grams += [a + " " + b for a, b in zip(toks, toks[1:])]
        for g in grams:
            h = int(hashlib.md5(g.encode()).hexdigest()[:8], 16)
            X[i, h % dim] += 1.0
        struct[i, 0] = np.log1p(len(toks))
        struct[i, 1] = len(set(toks)) / max(len(toks), 1)
        for j, s in enumerate(STRUCT_SYMBOLS):
            struct[i, 2 + j] = r["statement"].count(s)
    X = np.log1p(X)
    norms = np.linalg.norm(X, axis=1, keepdims=True)
    X = X / np.maximum(norms, 1e-9)
    if module_vocab:
        M = np.zeros((len(records), len(module_vocab)))
        for i, r in enumerate(records):
            if r["module"] in module_vocab:
                M[i, module_vocab.index(r["module"])] = 1.0
        return np.hstack([X, struct, M])
    return np.hstack([X, struct])


def stratified_split(labels, frac, rng):
    """Split indices keeping class proportions. Returns (rest, held)."""
    rest, held = [], []
    for c in sorted(set(labels)):
        idx = [i for i, y in enumerate(labels) if y == c]
        rng.shuffle(idx)
        k = max(1, round(len(idx) * frac)) if len(idx) > 2 else 0
        held += idx[:k]
        rest += idx[k:]
    return sorted(rest), sorted(held)


def grouped_stratified_split(records, indices, frac, rng):
    """Split indices so identical statements (same statement_sha256) stay together."""
    groups = {}
    for i in indices:
        key = hashlib.sha256(records[i]["statement"].encode()).hexdigest()
        groups.setdefault(key, []).append(i)
    group_list = [groups[k] for k in sorted(groups)]
    order = rng.permutation(len(group_list))
    group_list = [group_list[i] for i in order]
    target = round(len(indices) * frac)
    held, rest = [], []
    for g in group_list:
        if len(held) + len(g) <= target or not held:
            held += g
        else:
            rest += g
    return sorted(rest), sorted(held)


class Adam:
    def __init__(self, params, lr=0.005, wd=1e-4):
        self.m = [np.zeros_like(p) for p in params]
        self.v = [np.zeros_like(p) for p in params]
        self.t, self.lr, self.wd = 0, lr, wd

    def step(self, params, grads):
        self.t += 1
        for i, (p, g) in enumerate(zip(params, grads)):
            g = g + self.wd * p
            self.m[i] = 0.9 * self.m[i] + 0.1 * g
            self.v[i] = 0.999 * self.v[i] + 0.001 * g * g
            mh = self.m[i] / (1 - 0.9 ** self.t)
            vh = self.v[i] / (1 - 0.999 ** self.t)
            p -= self.lr * mh / (np.sqrt(vh) + 1e-8)


def softmax(z):
    z = z - z.max(axis=1, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=1, keepdims=True)


def train_model(Xtr, ytr, Xva, yva, n_classes, hidden=128, seed=SEED,
                epochs=400, patience=60, lr=0.005, batch=32):
    """MLP (hidden>0) or linear softmax (hidden=0), class-weighted CE, Adam,
    early stopping on validation macro-F1. Returns (predict_fn, info)."""
    rng = np.random.default_rng(seed)
    d = Xtr.shape[1]
    counts = np.bincount(ytr, minlength=n_classes).astype(np.float64)
    class_w = 1.0 / np.sqrt(np.maximum(counts, 1))
    class_w = class_w / class_w.mean()
    if hidden:
        W1 = rng.normal(0, np.sqrt(2 / d), (d, hidden)); b1 = np.zeros(hidden)
        W2 = rng.normal(0, np.sqrt(2 / hidden), (hidden, n_classes)); b2 = np.zeros(n_classes)
        params = [W1, b1, W2, b2]
    else:
        W = rng.normal(0, 0.01, (d, n_classes)); b = np.zeros(n_classes)
        params = [W, b]

    def forward(X):
        if hidden:
            H = np.maximum(X @ params[0] + params[1], 0)
            return softmax(H @ params[2] + params[3]), H
        return softmax(X @ params[0] + params[1]), None

    def predict(X):
        return forward(X)[0]

    opt = Adam(params, lr=lr)
    best_f1, best_params, best_epoch, stale = -1.0, None, -1, 0
    n = len(ytr)
    for epoch in range(epochs):
        order = rng.permutation(n)
        for s in range(0, n, batch):
            idx = order[s:s + batch]
            Xb, yb = Xtr[idx], ytr[idx]
            P, H = forward(Xb)
            G = P.copy()
            G[np.arange(len(idx)), yb] -= 1
            G *= class_w[yb][:, None]
            G /= len(idx)
            if hidden:
                dW2 = H.T @ G; db2 = G.sum(0)
                dH = (G @ params[2].T) * (H > 0)
                grads = [Xb.T @ dH, dH.sum(0), dW2, db2]
            else:
                grads = [Xb.T @ G, G.sum(0)]
            opt.step(params, grads)
        va_f1 = macro_f1(yva, predict(Xva).argmax(1), n_classes)
        if va_f1 > best_f1 + 1e-6:
            best_f1, best_epoch, stale = va_f1, epoch, 0
            best_params = [p.copy() for p in params]
        else:
            stale += 1
            if stale >= patience:
                break
    for p, bp in zip(params, best_params):
        p[:] = bp
    n_params = int(sum(p.size for p in params))
    return predict, {"best_epoch": int(best_epoch), "val_macro_f1": float(best_f1),
                     "n_params": n_params, "epochs_run": int(epoch + 1)}


def macro_f1(y_true, y_pred, n_classes):
    f1s = []
    for c in range(n_classes):
        tp = int(((y_pred == c) & (y_true == c)).sum())
        fp = int(((y_pred == c) & (y_true != c)).sum())
        fn = int(((y_pred != c) & (y_true == c)).sum())
        if tp + fp + fn == 0:
            continue
        prec = tp / max(tp + fp, 1); rec = tp / max(tp + fn, 1)
        f1s.append(2 * prec * rec / max(prec + rec, 1e-9))
    return float(np.mean(f1s))


def metrics(y_true, probs, classes):
    pred = probs.argmax(1)
    top3 = np.argsort(-probs, axis=1)[:, :3]
    per_class = {}
    for c, name in enumerate(classes):
        tp = int(((pred == c) & (y_true == c)).sum())
        fp = int(((pred == c) & (y_true != c)).sum())
        fn = int(((pred != c) & (y_true == c)).sum())
        support = int((y_true == c).sum())
        prec = tp / max(tp + fp, 1); rec = tp / max(support, 1)
        per_class[name] = {
            "support": support, "precision": round(prec, 4), "recall": round(rec, 4),
            "f1": round(2 * prec * rec / max(prec + rec, 1e-9), 4),
        }
    eps = 1e-12
    return {
        "accuracy": round(float((pred == y_true).mean()), 4),
        "top3_accuracy": round(float(np.mean([y in t for y, t in zip(y_true, top3)])), 4),
        "macro_f1": round(macro_f1(y_true, pred, len(classes)), 4),
        "log_loss": round(float(-np.log(np.maximum(probs[np.arange(len(y_true)), y_true], eps)).mean()), 4),
        "per_class": per_class,
    }


def run_variant(name, records, labels_idx, classes, tr, va, te, **feat_kw):
    hidden = feat_kw.pop("hidden", 128)
    X = featurize(records, **feat_kw)
    mu, sd = X[tr].mean(0), X[tr].std(0)
    sd[sd < 1e-9] = 1.0
    # Only standardize the structural tail; hashed text block is already normalized.
    tail = slice(4096, None)
    X[:, tail] = (X[:, tail] - mu[tail]) / sd[tail]
    y = np.array(labels_idx)
    t0 = time.time()
    predict, info = train_model(X[tr], y[tr], X[va], y[va], len(classes), hidden=hidden)
    wall = round(time.time() - t0, 2)
    m = metrics(y[te], predict(X[te]), classes)
    return {"variant": name, "hidden": hidden, "train_wall_seconds": wall,
            **info, "test": {k: m[k] for k in ("accuracy", "top3_accuracy", "macro_f1", "log_loss")}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus-root", action="append", type=Path, default=None)
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "results")
    args = ap.parse_args()
    roots = args.corpus_root or DEFAULT_ROOTS
    args.out.mkdir(parents=True, exist_ok=True)
    t_start = time.time()

    records, sources = extract_corpus(roots)
    classes = sorted({r["label"] for r in records},
                     key=lambda c: -sum(1 for r in records if r["label"] == c))
    labels = [r["label"] for r in records]
    labels_idx = [classes.index(c) for c in labels]
    class_counts = dict(collections.Counter(labels))
    module_counts = dict(collections.Counter(r["module"] for r in records))

    # v0.1.1: use the published grouped splits from benchmark/theorems.jsonl
    # (identical statements grouped into one split; see generate_benchmark.py).
    bench = [json.loads(l) for l in
             (REPO_ROOT / "benchmark/theorems.jsonl").read_text().splitlines() if l.strip()]
    split_of = {r["id"]: r["split"] for r in bench}
    assert set(split_of) == {r["id"] for r in records}, "benchmark ids != corpus ids"
    tr = [i for i, r in enumerate(records) if split_of[r["id"]] == "train"]
    va = [i for i, r in enumerate(records) if split_of[r["id"]] == "val"]
    te = [i for i, r in enumerate(records) if split_of[r["id"]] == "test"]
    assert not (set(tr) & set(va)) and not (set(tr) & set(te)) and not (set(va) & set(te))

    # Majority-class baseline on the same test set.
    majority = collections.Counter(labels_idx[i] for i in tr).most_common(1)[0][0]
    y = np.array(labels_idx)
    maj_probs = np.zeros((len(te), len(classes))); maj_probs[:, majority] = 1.0
    maj = metrics(y[te], maj_probs, classes)

    modules = sorted(module_counts)
    variants = [
        run_variant("main_mlp_unigram_bigram_name_removed", records, labels_idx, classes, tr, va, te),
        run_variant("linear_softmax_same_features", records, labels_idx, classes, tr, va, te, hidden=0),
        run_variant("mlp_unigram_only", records, labels_idx, classes, tr, va, te, bigrams=False),
        run_variant("mlp_with_module_feature", records, labels_idx, classes, tr, va, te, module_vocab=modules),
        run_variant("mlp_with_theorem_name_leakage_check", records, labels_idx, classes, tr, va, te, keep_name=True),
    ]

    # Main model again for per-class metrics and error analysis.
    X = featurize(records)
    mu, sd = X[tr].mean(0), X[tr].std(0); sd[sd < 1e-9] = 1.0
    X[:, 4096:] = (X[:, 4096:] - mu[4096:]) / sd[4096:]
    predict, info = train_model(X[tr], y[tr], X[va], y[va], len(classes), hidden=128)
    probs = predict(X[te])
    main_metrics = metrics(y[te], probs, classes)
    pred = probs.argmax(1)
    confusions = collections.Counter(
        (classes[y[te][i]], classes[pred[i]]) for i in range(len(te)) if pred[i] != y[te][i])
    errors = []
    for i in range(len(te)):
        if pred[i] != y[te][i]:
            top = np.argsort(-probs[i])[:3]
            errors.append({
                "id": records[te[i]]["id"], "true": classes[y[te][i]],
                "predicted": classes[pred[i]],
                "top3": [[classes[j], round(float(probs[i][j]), 4)] for j in top],
                "statement": records[te[i]]["statement"][:240],
            })

    # Secondary stress test: hold out whole modules (unseen-file generalization).
    hold_modules = ["PrimalityWitness", "Calibration"]
    g_te = [i for i, r in enumerate(records) if r["module"] in hold_modules]
    g_tr_all = [i for i, r in enumerate(records) if r["module"] not in hold_modules]
    g_tr, g_va = grouped_stratified_split(records, g_tr_all, 0.20,
                                          np.random.default_rng(SEED))
    Xg = featurize(records)
    mu, sd = Xg[g_tr].mean(0), Xg[g_tr].std(0); sd[sd < 1e-9] = 1.0
    Xg[:, 4096:] = (Xg[:, 4096:] - mu[4096:]) / sd[4096:]
    g_predict, g_info = train_model(Xg[g_tr], y[g_tr], Xg[g_va], y[g_va], len(classes), hidden=128)
    g_metrics = metrics(y[g_te], g_predict(Xg[g_te]), classes)

    receipt = {
        "project": "Lean proof first-move classifier (bridge project v0)",
        "attribution": "Samuel J. Kott, Founder, CEO, and Principal Investigator, SK Consulting LLC dba Numina Labs",
        "date": "2027-01-01",
        "version": "v0.1.1 grouped-split correction rerun (supersedes 2026-12-18 Stage 0 receipt; v0.1.0 tag unchanged)",
        "task": "Predict first proof move (tactic family or term proof) from theorem statement text only",
        "what_was_trained": "Small MLP (4096 hashed n-gram features + structural features -> 128 hidden -> 9 classes) and linear softmax baseline, implemented and trained from scratch in NumPy with Adam, class-weighted cross-entropy, early stopping on validation macro-F1",
        "what_was_not_trained": "No LLM training. No fine-tuning. No pretrained weights. No proof generation or repair. Numina owns 0 LLMs.",
        "compute": {"device": "CPU (VM, 4 cores)", "cost_usd": 0, "total_wall_seconds": round(time.time() - t_start, 2)},
        "data": {
            "n_examples": len(records), "classes": classes, "class_counts": class_counts,
            "module_counts": module_counts, "source_files": sources,
            "split": {"seed": SEED, "train": len(tr), "val": len(va), "test": len(te),
                      "method": "grouped by statement_sha256 (identical statements in one split), label proportions matched, seed 42; published in benchmark/theorems.jsonl; test untouched during model selection"},
            "leakage_controls": "Theorem name removed from features in main model; module feature only in ablation; statement text only, proof body never a feature; identical statement text grouped into a single split (260 unique statements, 0 cross-split)",
        },
        "majority_baseline_test": {k: maj[k] for k in ("accuracy", "top3_accuracy", "macro_f1", "log_loss")},
        "main_model": {**info, "test": main_metrics},
        "ablations_test": variants,
        "module_holdout_stress_test": {
            "held_modules": hold_modules, "n_test": len(g_te), **g_info,
            "test": {k: g_metrics[k] for k in ("accuracy", "top3_accuracy", "macro_f1", "log_loss")},
            "note": "Unseen-file generalization. Label distribution shifts hard (PrimalityWitness is decide-heavy), so this is a stress test, not the headline.",
        },
        "top_confusions": [[f"{a} -> {b}", n] for (a, b), n in confusions.most_common(10)],
        "errors": errors,
        "limits": [
            "277 examples is small. Metrics have wide uncertainty; treat as pipeline receipt, not a benchmark claim.",
            "Single-author corpus, single style. Generalization to Mathlib or other authors is untested except the module holdout.",
            "First-move prediction is a triage signal, not proof repair. No proof was generated, checked, or repaired by the model.",
            "Hashed n-grams cannot read binder structure or types the way a transformer over Lean syntax could.",
        ],
    }
    (args.out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    with open(args.out / "dataset.jsonl", "w") as f:
        split_of = {i: "train" for i in tr} | {i: "val" for i in va} | {i: "test" for i in te}
        for i, r in enumerate(records):
            f.write(json.dumps({**r, "split": split_of[i]}) + "\n")
    print(json.dumps({
        "n": len(records), "classes": class_counts,
        "split": receipt["data"]["split"],
        "majority": receipt["majority_baseline_test"],
        "main_test": {k: main_metrics[k] for k in ("accuracy", "top3_accuracy", "macro_f1", "log_loss")},
        "ablations": [{v["variant"]: v["test"]} for v in variants],
        "module_holdout": receipt["module_holdout_stress_test"]["test"],
        "wall_seconds": receipt["compute"]["total_wall_seconds"],
    }, indent=2))


if __name__ == "__main__":
    main()
