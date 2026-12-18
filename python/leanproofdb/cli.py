"""LeanProofDB CLI: ingest, stats, search, export, held-out, proof-search."""
from __future__ import annotations
import argparse, json, sys
from pathlib import Path
from . import db
from .proof_search import MockModel, LlamaCliModel, run_proof_search

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="leanproofdb")
    ap.add_argument("--db", default="leanproof.db")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("ingest"); p.add_argument("jsonl")
    sub.add_parser("stats")
    p = sub.add_parser("search"); p.add_argument("query"); p.add_argument("--limit", type=int, default=20)
    p = sub.add_parser("export"); p.add_argument("out"); p.add_argument("--split")
    p = sub.add_parser("held-out"); p.add_argument("--n", type=int, default=20)
    p = sub.add_parser("proof-search")
    p.add_argument("--n", type=int, default=20)
    p.add_argument("--model", choices=["mock-sorry", "mock-garbage", "mock-decide", "qwen"], default="mock-sorry")
    p.add_argument("--llama-bin"); p.add_argument("--model-path")
    p.add_argument("--repair", action="store_true")
    p.add_argument("--timeout", type=int, default=120)
    p.add_argument("--receipt")
    args = ap.parse_args(argv)
    conn = db.connect(args.db)
    if args.cmd == "ingest":
        print(json.dumps(db.ingest_dataset(conn, args.jsonl)))
    elif args.cmd == "stats":
        print(json.dumps(db.stats(conn), indent=2))
    elif args.cmd == "search":
        print(json.dumps(db.search(conn, args.query, args.limit), indent=2))
    elif args.cmd == "export":
        print(json.dumps({"exported": db.export_dataset(conn, args.out, args.split)}))
    elif args.cmd == "held-out":
        print(json.dumps(db.held_out(conn, args.n), indent=2))
    elif args.cmd == "proof-search":
        if args.model == "qwen":
            if not (args.llama_bin and args.model_path):
                print("qwen requires --llama-bin and --model-path", file=sys.stderr); return 2
            model = LlamaCliModel(args.llama_bin, args.model_path)
        else:
            model = MockModel(args.model.removeprefix("mock-"))
        result = run_proof_search(conn, db.held_out(conn, args.n), model,
                                  repair=args.repair, timeout_s=args.timeout)
        summary = {"run_id": result["run_id"], "metrics": result["metrics"],
                   "traces": [{k: t[k] for k in ("theorem_id", "sample_index", "reward",
                              "statement_sha256", "proof_text", "axioms")} |
                              {"compiled": t["compile"]["compiled"],
                               "error_class": t["compile"]["error_class"]}
                              for t in result["traces"]]}
        if args.receipt:
            Path(args.receipt).write_text(json.dumps(summary, indent=2))
        print(json.dumps(summary, indent=2))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
