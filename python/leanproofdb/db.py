"""LeanProofDB: SQLite store for Lean theorems, splits, model runs, eval traces.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator,
SK Consulting LLC dba Numina Labs.
"""
from __future__ import annotations
import hashlib, json, sqlite3
from pathlib import Path

SCHEMA = Path(__file__).with_name("schema.sql")

def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()

def connect(path: str | Path) -> sqlite3.Connection:
    conn = sqlite3.connect(str(path))
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    conn.executescript(SCHEMA.read_text())
    return conn

def ingest_dataset(conn, jsonl_path, split_seed: int = 42) -> dict:
    rows = [json.loads(l) for l in Path(jsonl_path).read_text().splitlines() if l.strip()]
    modules = sorted({r["module"] for r in rows})
    for m in modules:
        project = "lean-sightline" if m == "Calibration" else "numina-auth-model"
        toolchain = "leanprover/lean4:v4.36.0" if m == "Calibration" else "leanprover/lean4:v4.35.0"
        conn.execute("INSERT OR IGNORE INTO modules VALUES (?,?,?,?,?)",
                     (m, project, None, None, toolchain))
    for r in rows:
        conn.execute(
            "INSERT OR REPLACE INTO theorems VALUES (?,?,?,?,?,?,?,?)",
            (r["id"], r["module"], r["name"], r["statement"],
             sha256_text(r["statement"]), r.get("proof_text"), r.get("label"), None))
        conn.execute("INSERT OR REPLACE INTO theorem_splits VALUES (?,?,?)",
                     (r["id"], r["split"], split_seed))
        conn.execute("DELETE FROM theorems_fts WHERE theorem_id=?", (r["id"],))
        conn.execute("INSERT INTO theorems_fts VALUES (?,?,?,?)",
                     (r["id"], r["name"], r["statement"], r["module"]))
    conn.commit()
    return {"theorems": len(rows), "modules": len(modules)}

def stats(conn) -> dict:
    q = lambda sql: conn.execute(sql).fetchone()[0]
    by_split = dict(conn.execute(
        "SELECT split_name, COUNT(*) FROM theorem_splits GROUP BY split_name"))
    by_label = dict(conn.execute(
        "SELECT tactic_label, COUNT(*) FROM theorems GROUP BY tactic_label"))
    return {"theorems": q("SELECT COUNT(*) FROM theorems"),
            "modules": q("SELECT COUNT(*) FROM modules"),
            "by_split": by_split, "by_label": by_label,
            "model_runs": q("SELECT COUNT(*) FROM model_runs"),
            "eval_attempts": q("SELECT COUNT(*) FROM eval_attempts")}

def search(conn, query: str, limit: int = 20) -> list[dict]:
    rows = conn.execute(
        "SELECT theorem_id, name, statement, module_id FROM theorems_fts "
        "WHERE theorems_fts MATCH ? LIMIT ?", (query, limit)).fetchall()
    return [dict(r) for r in rows]

def held_out(conn, n: int = 20, split: str = "test") -> list[dict]:
    """Deterministic held-out sample: order by statement hash, take n."""
    rows = conn.execute(
        "SELECT t.* FROM theorems t JOIN theorem_splits s ON s.theorem_id=t.theorem_id "
        "WHERE s.split_name=? ORDER BY t.statement_sha256 LIMIT ?", (split, n)).fetchall()
    return [dict(r) for r in rows]

def export_dataset(conn, out_path, split: str | None = None) -> int:
    sql = ("SELECT t.theorem_id id, t.module_id module, t.name, t.statement, "
           "t.tactic_label label, s.split_name split FROM theorems t "
           "JOIN theorem_splits s ON s.theorem_id=t.theorem_id")
    args = ()
    if split:
        sql += " WHERE s.split_name=?"; args = (split,)
    rows = [dict(r) for r in conn.execute(sql + " ORDER BY t.theorem_id", args)]
    Path(out_path).write_text("\n".join(json.dumps(r) for r in rows) + "\n")
    return len(rows)

def record_run(conn, run: dict) -> None:
    conn.execute("INSERT OR REPLACE INTO model_runs VALUES (?,?,?,?,?,?,?,?)",
                 (run["run_id"], run["stage"], run["model_name"], run.get("model_version"),
                  run["started_at"], run.get("finished_at"),
                  json.dumps(run.get("config", {})), run.get("status", "running")))
    conn.commit()

def record_attempt(conn, a: dict) -> None:
    conn.execute("INSERT OR REPLACE INTO eval_attempts VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                 (a["attempt_id"], a["run_id"], a["theorem_id"], a.get("sample_index", 0),
                  a.get("prompt_sha256"), sha256_text(a["proof_text"]) if a.get("proof_text") else None,
                  a.get("proof_text"), a.get("tokens_in"), a.get("tokens_out"),
                  a.get("latency_ms"), a.get("reward")))
    c = a["compile"]
    conn.execute("INSERT OR REPLACE INTO compile_results VALUES (?,?,?,?,?,?)",
                 (a["attempt_id"], int(c["compiled"]), c.get("exit_code"),
                  c.get("error_class"), (c.get("stderr") or "")[:2000], c.get("compile_ms")))
    ax = a.get("axioms", [])
    conn.execute("INSERT OR REPLACE INTO axiom_checks VALUES (?,?,?)",
                 (a["attempt_id"], json.dumps(ax), int("sorryAx" in ax)))
    conn.commit()

def run_metrics(conn, run_id: str) -> dict:
    rows = conn.execute(
        "SELECT c.compiled, x.has_sorry_ax, a.tokens_out, a.latency_ms "
        "FROM eval_attempts a JOIN compile_results c ON c.attempt_id=a.attempt_id "
        "LEFT JOIN axiom_checks x ON x.attempt_id=a.attempt_id WHERE a.run_id=?",
        (run_id,)).fetchall()
    n = len(rows)
    solved = sum(1 for r in rows if r[0] and not r[1])
    compiled = sum(1 for r in rows if r[0])
    return {"attempts": n, "compiled": compiled,
            "compile_rate": compiled / n if n else 0.0,
            "solved_no_sorry": solved,
            "pass_at_1": solved / n if n else 0.0,
            "sorry_ax_rate": (sum(1 for r in rows if r[1]) / n) if n else 0.0,
            "tokens_out_total": sum(r[2] or 0 for r in rows),
            "latency_ms_mean": (sum(r[3] or 0 for r in rows) / n) if n else 0.0}
