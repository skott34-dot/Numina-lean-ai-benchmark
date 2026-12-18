-- LeanProofDB schema v1. SQLite now, Postgres-compatible by design:
-- TEXT ids, INTEGER booleans (0/1), ISO-8601 TEXT timestamps, no SQLite-only
-- types in core tables. FTS5 virtual table is the only SQLite-specific part;
-- on Postgres replace it with tsvector + GIN index (see docs/postgres-notes.md).
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS modules (
  module_id   TEXT PRIMARY KEY,
  project     TEXT NOT NULL,
  source_path TEXT,
  source_sha256 TEXT,
  lean_toolchain TEXT
);

CREATE TABLE IF NOT EXISTS theorems (
  theorem_id    TEXT PRIMARY KEY,
  module_id     TEXT NOT NULL REFERENCES modules(module_id),
  name          TEXT NOT NULL,
  statement     TEXT NOT NULL,
  statement_sha256 TEXT NOT NULL,
  proof_text    TEXT,
  tactic_label  TEXT,
  difficulty_tier TEXT,
  UNIQUE(module_id, name)
);

CREATE TABLE IF NOT EXISTS theorem_splits (
  theorem_id TEXT NOT NULL REFERENCES theorems(theorem_id),
  split_name TEXT NOT NULL CHECK (split_name IN ('train','val','test')),
  split_seed INTEGER NOT NULL,
  PRIMARY KEY (theorem_id, split_seed)
);

CREATE TABLE IF NOT EXISTS model_runs (
  run_id      TEXT PRIMARY KEY,
  stage       TEXT NOT NULL,
  model_name  TEXT NOT NULL,
  model_version TEXT,
  started_at  TEXT NOT NULL,
  finished_at TEXT,
  config_json TEXT NOT NULL DEFAULT '{}',
  status      TEXT NOT NULL DEFAULT 'running'
);

CREATE TABLE IF NOT EXISTS eval_attempts (
  attempt_id  TEXT PRIMARY KEY,
  run_id      TEXT NOT NULL REFERENCES model_runs(run_id),
  theorem_id  TEXT NOT NULL REFERENCES theorems(theorem_id),
  sample_index INTEGER NOT NULL DEFAULT 0,
  prompt_sha256 TEXT,
  proof_sha256  TEXT,
  proof_text  TEXT,
  tokens_in   INTEGER,
  tokens_out  INTEGER,
  latency_ms  INTEGER,
  reward      REAL
);

CREATE TABLE IF NOT EXISTS compile_results (
  attempt_id  TEXT PRIMARY KEY REFERENCES eval_attempts(attempt_id),
  compiled    INTEGER NOT NULL CHECK (compiled IN (0,1)),
  exit_code   INTEGER,
  error_class TEXT,
  stderr_excerpt TEXT,
  compile_ms  INTEGER
);

CREATE TABLE IF NOT EXISTS axiom_checks (
  attempt_id  TEXT PRIMARY KEY REFERENCES eval_attempts(attempt_id),
  axioms_json TEXT NOT NULL DEFAULT '[]',
  has_sorry_ax INTEGER NOT NULL DEFAULT 0 CHECK (has_sorry_ax IN (0,1))
);

CREATE TABLE IF NOT EXISTS receipts (
  receipt_id  TEXT PRIMARY KEY,
  run_id      TEXT REFERENCES model_runs(run_id),
  kind        TEXT NOT NULL,
  path        TEXT,
  sha256      TEXT NOT NULL,
  created_at  TEXT NOT NULL,
  summary_json TEXT NOT NULL DEFAULT '{}'
);

CREATE INDEX IF NOT EXISTS idx_theorems_module ON theorems(module_id);
CREATE INDEX IF NOT EXISTS idx_theorems_label ON theorems(tactic_label);
CREATE INDEX IF NOT EXISTS idx_splits_name ON theorem_splits(split_name);
CREATE INDEX IF NOT EXISTS idx_attempts_run ON eval_attempts(run_id);
CREATE INDEX IF NOT EXISTS idx_attempts_theorem ON eval_attempts(theorem_id);

CREATE VIRTUAL TABLE IF NOT EXISTS theorems_fts USING fts5(
  theorem_id UNINDEXED, name, statement, module_id UNINDEXED
);
