"""Automated proof search loop.

Feeds theorem statements to an LLM, captures generated Lean tactics, verifies
against the Lean compiler, logs success/failure traces into LeanProofDB.

Safety rules, enforced in code:
- Statement hash pinning: the statement sent to the model is hashed; the
  compiled file is built from the pinned statement text, never from model
  output. The model may only supply the proof body after ':= '.
- sorry / admit in generated proof: rejected before compile (reward 0).
- sorryAx in #print axioms output: attempt compiled but not solved.
- Compiler timeout per attempt; stdout and stderr captured into the trace.
- Retry/repair: optional second sample with the compiler error fed back.

Attribution: Samuel J. Kott, Founder, CEO, and Principal Investigator,
SK Consulting LLC dba Numina Labs. Numina owns 0 LLMs; Qwen3-4B is an
open-weight base model, not Numina-owned or Numina-trained.
"""
from __future__ import annotations
import os, re, subprocess, tempfile, time, uuid
from pathlib import Path
from .db import sha256_text, record_run, record_attempt, run_metrics

HOME = Path.home()
MODULE_IMPORT = {  # module -> (import line, lean search path dir, elan toolchain)
    "Calibration": ("import Sightline.Calibration",
                    HOME / "workspace/numina-production/lean-sightline/.lake/build/lib/lean",
                    "leanprover/lean4:v4.36.0"),
}
DEFAULT_IMPORT = ("import NuminaAuth",
                  HOME / "workspace/numina-auth-model/.lake/build/lib/lean",
                  "leanprover/lean4:v4.35.0")
LEAN_BIN = HOME / ".elan/bin/lean"
MODULE_NAMESPACE = {"Basic": "NuminaAuth", "PowModBin": "ModPField",
                    "PowModBinGen": "ModPField", "PrimalityWitness": "ModPField",
                    "Calibration": None}

PROMPT_TEMPLATE = """You are proving a theorem in Lean 4. Reply with only the proof body
that follows ':= ', either a term or 'by' followed by tactics. No explanation,
no markdown fences, no sorry, no admit, no new axioms.

{statement} :="""

def build_prompt(statement: str) -> str:
    return PROMPT_TEMPLATE.format(statement=statement)

def extract_proof(raw: str) -> str:
    """Strip markdown fences and any repeated statement; keep proof body only."""
    text = raw.strip()
    fence = re.search(r"```(?:lean)?\s*(.*?)```", text, re.S)
    if fence:
        text = fence.group(1).strip()
    if ":=" in text:  # model repeated the statement; take body after last :=
        text = text.rsplit(":=", 1)[1].strip()
    return text

def reject_reason(proof: str) -> str | None:
    if not proof:
        return "empty_proof"
    if re.search(r"\b(sorry|admit)\b", proof):
        return "sorry_rejected"
    if re.search(r"^\s*(axiom|theorem|lemma)\b", proof, re.M):
        return "declaration_smuggling"
    return None

def lean_check(module: str, statement: str, proof: str, timeout_s: int = 120) -> dict:
    """Compile pinned statement + generated proof; capture stdout/stderr; axiom check."""
    imp, search_path, toolchain = MODULE_IMPORT.get(module, DEFAULT_IMPORT)
    renamed = re.sub(r"^(theorem|lemma)\s+\S+", r"\1 eval_target", statement, count=1)
    ns = MODULE_NAMESPACE.get(module, module)
    open_line = f"open {ns}\n" if ns else ""
    source = f"{imp}\n{open_line}\n{renamed} := {proof}\n\n#print axioms eval_target\n"
    started = time.time()
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "EvalTarget.lean"
        f.write_text(source)
        env = dict(os.environ)
        env["LEAN_PATH"] = str(search_path)
        env["ELAN_TOOLCHAIN"] = toolchain
        try:
            p = subprocess.run([str(LEAN_BIN), str(f)], capture_output=True,
                               text=True, timeout=timeout_s, env=env)
            out, err, code = p.stdout, p.stderr, p.returncode
        except subprocess.TimeoutExpired as e:
            out, err, code = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), "timeout", -1
    axioms = []
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if m:
        axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    elif "does not depend on any axioms" in out:
        axioms = []
    compiled = code == 0
    error_class = None
    if not compiled:
        error_class = "timeout" if code == -1 else (
            "unknown_identifier" if "unknown identifier" in (err + out) else
            "type_mismatch" if "type mismatch" in (err + out) else "compile_error")
    return {"compiled": compiled, "exit_code": code, "error_class": error_class,
            "stdout": out[:4000], "stderr": err[:4000], "axioms": axioms,
            "compile_ms": int((time.time() - started) * 1000),
            "source_sha256": sha256_text(source)}

class MockModel:
    """Deterministic dry-run model. Modes: sorry, garbage, echo_label_tactic."""
    name = "mock"; version = "dry-run"
    def __init__(self, mode: str = "sorry"):
        self.mode = mode
    def generate(self, prompt: str) -> dict:
        t0 = time.time()
        text = {"sorry": "by sorry", "garbage": "by exact this_is_not_a_proof",
                "decide": "by decide"}.get(self.mode, "by sorry")
        return {"text": text, "tokens_in": len(prompt.split()),
                "tokens_out": len(text.split()),
                "latency_ms": int((time.time() - t0) * 1000)}

class LlamaCliModel:
    """Local llama.cpp runner. Command is explicit config, never guessed."""
    def __init__(self, binary: str, model_path: str, max_tokens: int = 512):
        self.binary, self.model_path, self.max_tokens = binary, model_path, max_tokens
        self.name, self.version = "Qwen3-4B-Q4_K_M", "llama.cpp local"
    def generate(self, prompt: str) -> dict:
        t0 = time.time()
        p = subprocess.run([self.binary, "-m", self.model_path, "-p", prompt,
                            "-n", str(self.max_tokens), "--temp", "0.7",
                            "--no-display-prompt"],
                           capture_output=True, text=True, timeout=900)
        if p.returncode != 0:
            raise RuntimeError(f"llama-cli failed rc={p.returncode}: {p.stderr[:500]}")
        return {"text": p.stdout.strip(), "tokens_in": len(prompt.split()),
                "tokens_out": len(p.stdout.split()),
                "latency_ms": int((time.time() - t0) * 1000)}

def reward_for(compiled: bool, axioms: list, rejected: str | None) -> float:
    if rejected:
        return 0.0
    if compiled and "sorryAx" not in axioms:
        return 1.0
    if compiled:
        return 0.1
    return 0.0

def run_proof_search(conn, theorems: list[dict], model, stage: str = "stage1-baseline",
                     repair: bool = False, timeout_s: int = 120) -> dict:
    run_id = f"{stage}-{uuid.uuid4().hex[:8]}"
    record_run(conn, {"run_id": run_id, "stage": stage, "model_name": model.name,
                      "model_version": getattr(model, "version", None),
                      "started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                      "config": {"n_theorems": len(theorems), "repair": repair,
                                 "timeout_s": timeout_s}, "status": "running"})
    traces = []
    for th in theorems:
        pinned_hash = sha256_text(th["statement"])
        attempts = 2 if repair else 1
        feedback = ""
        for sample in range(attempts):
            prompt = build_prompt(th["statement"]) + feedback
            gen = model.generate(prompt)
            proof = extract_proof(gen["text"])
            rejected = reject_reason(proof)
            if rejected:
                check = {"compiled": False, "exit_code": None, "error_class": rejected,
                         "stdout": "", "stderr": rejected, "axioms": [], "compile_ms": 0}
            else:
                assert sha256_text(th["statement"]) == pinned_hash  # hash pinning
                check = lean_check(th["module_id"], th["statement"], proof, timeout_s)
            reward = reward_for(check["compiled"], check["axioms"], rejected)
            attempt = {"attempt_id": f"{run_id}-{th['theorem_id']}-{sample}",
                       "run_id": run_id, "theorem_id": th["theorem_id"],
                       "sample_index": sample, "prompt_sha256": sha256_text(prompt),
                       "proof_text": proof, "tokens_in": gen["tokens_in"],
                       "tokens_out": gen["tokens_out"], "latency_ms": gen["latency_ms"],
                       "reward": reward, "compile": check, "axioms": check["axioms"]}
            record_attempt(conn, attempt)
            traces.append({**attempt, "statement_sha256": pinned_hash,
                           "stdout": check["stdout"], "stderr": check["stderr"]})
            if reward == 1.0:
                break
            feedback = (f"\n\nPrevious attempt failed ({check['error_class']}): "
                        f"{check['stderr'][:500]}\nTry a different proof.")
    metrics = run_metrics(conn, run_id)
    conn.execute("UPDATE model_runs SET status='complete', finished_at=? WHERE run_id=?",
                 (time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), run_id))
    conn.commit()
    return {"run_id": run_id, "metrics": metrics, "traces": traces}
