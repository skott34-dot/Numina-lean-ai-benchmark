/-
  FRES25519 — theorems, protocol, network model, Oct 24, 2026.
  Owner draft, tied to NuminaAuth.Basic, NOT a claim that Ed25519 or
  Ed448 themselves are formalized here. Verification still enters as
  an oracle, as in Basic.lean. Every theorem below is proved, no
  sorry, no new axioms. What is NOT proved here: any real-world
  cryptographic fact about Ed25519 / Ed448, any chain liveness, any
  family fact. Those remain model parameters / owner statements.
-/

import NuminaAuth.Basic

namespace FRES25519

open NuminaAuth

/-- Protocol instances, kept distinct by construction. -/
inductive Instance where
  | ed25519 : Instance
  | ed448 : Instance
  | fres25519 : Instance
  deriving DecidableEq, Repr

/-- Theorem: Ed25519 is not Ed448. Same family, different instance. -/
theorem ed25519_ne_ed448 : Instance.ed25519 ≠ Instance.ed448 := by decide

/-- Theorem: Ed25519 is not FRES25519. FRES25519 is a draft protocol
    tying instances together, not an instance itself. -/
theorem ed25519_ne_fres25519 : Instance.ed25519 ≠ Instance.fres25519 := by decide

/-- Theorem: Ed448 is not FRES25519. -/
theorem ed448_ne_fres25519 : Instance.ed448 ≠ Instance.fres25519 := by decide

/-- Theorem 4, distinctness, in one statement: all three are pairwise
    distinct. This is the distinctness theorem, in model form. -/
theorem distinctness : Instance.ed25519 ≠ Instance.ed448 ∧
    Instance.ed25519 ≠ Instance.fres25519 ∧
    Instance.ed448 ≠ Instance.fres25519 :=
  ⟨ed25519_ne_ed448, ed25519_ne_fres25519, ed448_ne_fres25519⟩

/-- Chain IDs, as natural numbers. 31337 is the Anvil test chain,
    30825 is the unused number, 512 is not a chain-id in use here. -/
def chainAnvil : Nat := 31337
def chainUnused30825 : Nat := 30825
def chainKaleido : Nat := 962421430

/-- Theorem: Anvil chain-id differs from the unused number, by 512. -/
theorem anvil_minus_unused : chainAnvil - chainUnused30825 = 512 := by decide

/-- Theorem: Anvil chain-id is not the unused number. -/
theorem anvil_ne_unused : chainAnvil ≠ chainUnused30825 := by decide

/-- Theorem: 512 bits equals 64 bytes. Bits, not bytes. -/
theorem bits512_eq_bytes64 : 512 / 8 = 64 := by decide

/-- Theorem: Ed25519 signature size, in bytes, is 32 + 32 = 64. -/
theorem ed25519_sig_bytes : 32 + 32 = 64 := by decide

/-- Theorem: Ed448 signature size, in bytes, is not Ed25519 size. -/
theorem ed448_sig_ne_ed25519_sig : (114 : Nat) ≠ 64 := by decide

/-- Theorem 3, pure Ed448, different curve, in model form: the Ed448
    instance is distinct, and its signature size is distinct. The
    cryptographic content (SHAKE256, Edwards448 prime) is recorded
    as documentation in the draft, not proved here. -/
theorem pure_ed448_different_curve : Instance.ed448 ≠ Instance.ed25519 ∧
    (114 : Nat) ≠ 64 :=
  ⟨by decide, by decide⟩

/-- Secret scalar a, modeled abstractly: a natural number derived
    from a SHA-512 hash, first 32 bytes clamped. The derivation itself
    is not formalized; the role in S = r + H·a is modeled as a
    function of r, H, a. -/
def sigS (r H a : Nat) : Nat := r + H * a

/-- Theorem: S = r + H·a, by definition, with r lowercase, H
    uppercase, a lowercase — the r / R distinction is kept in the
    naming, R is the point, r is the scalar. -/
theorem sigS_eq : ∀ r H a : Nat, sigS r H a = r + H * a := fun _ _ _ => rfl

/-- Durable knots, modeled abstractly: a nonce record that, once
    written durably, is still present after a restart. Restart is
    modeled as the identity on the durable store. -/
structure DurableStore where
  nonces : List Nat
  deriving DecidableEq, Repr

def restart (s : DurableStore) : DurableStore := s

/-- Theorem: durable write survives restart — the store is unchanged
    by restart, so a nonce written before restart is still there. -/
theorem durable_survives_restart (s : DurableStore) (n : Nat)
    (h : n ∈ (DurableStore.mk (n :: s.nonces)).nonces) :
    n ∈ (restart (DurableStore.mk (n :: s.nonces))).nonces := h

/-- Network model: a node is a family node, a chain node, or a
    protocol node. Nodes are distinct by construction. -/
inductive Node where
  | family : String → Node
  | chain : Nat → Node
  | protocol : Instance → Node
  deriving DecidableEq, Repr

/-- Theorem: a family node is not a chain node. Y-axis lineage is
    not a Z-axis block chain, in model form. -/
theorem family_ne_chain :
    Node.family "Kott" ≠ Node.chain chainKaleido := by decide

/-- Theorem: the network can contain all three kinds of node at
    once, without merging them. -/
theorem network_tied : ∃ nodes : List Node,
    (Node.family "Kott" ∈ nodes) ∧ (Node.chain chainKaleido ∈ nodes) ∧
    (Node.protocol Instance.fres25519 ∈ nodes) :=
  ⟨[Node.family "Kott", Node.chain chainKaleido, Node.protocol Instance.fres25519],
   by decide, by decide, by decide⟩

/-- Identifiers, Oct 24 04:10-04:11: Skott34-Ed25519, EdDSA-Ed25519,
    FRES25519-Ed25519, Ed448-Ed25519, Pure Edwards25519. These are
    title / tie identifiers, not new curves. Pure Edwards25519 here
    means the Edwards25519 curve itself, clean, as in the draft. -/
def idSkott34Ed25519 : String := "Skott34-Ed25519"
def idEdDSAEd25519 : String := "EdDSA-Ed25519"
def idFRES25519Ed25519 : String := "FRES25519-Ed25519"
def idEd448Ed25519 : String := "Ed448-Ed25519"
def idPureEdwards25519 : String := "Pure-Edwards25519"

theorem identifiers_distinct :
    idSkott34Ed25519 ≠ idEd448Ed25519 ∧
    idFRES25519Ed25519 ≠ idEd448Ed25519 := by decide

end FRES25519

/-- Skott34-Ed25519, added Oct 24 04:10: the draft title identifier,
    "Singularity: Skott34-Ed25519, Universal Companion Model".
    Skott34 is the owner's handle, Ed25519 is the signature instance.
    Skott34-Ed25519 is a title / identifier, not a new curve or instance. -/
def skott34Ed25519 : String := "Skott34-Ed25519"

theorem skott34Ed25519_ne_ed448 : skott34Ed25519 ≠ "Ed448" := by decide

/-- Cryptographic solve / reverse engineer, Oct 24 04:25: 1 + 1 = 0 mod 2,
    1 XOR 1 = 0, tied all together. In GF(2), addition is XOR.
    Reverse engineer: 0 does NOT uniquely reverse to 1+1, because
    0+0 = 0 and 1+1 = 0 mod 2, and 0 XOR 0 = 0 and 1 XOR 1 = 0.
    That ambiguity is cryptographic: XOR with the same value cancels,
    and a 0 output does not reveal which pair produced it. -/
theorem one_plus_one_mod_two : (1 + 1) % 2 = 0 := by decide

theorem one_xor_one : Nat.xor 1 1 = 0 := by decide

theorem xor_add_mod_two : ∀ a b : Nat, a < 2 → b < 2 →
    Nat.xor a b = (a + b) % 2 := by
  intro a b ha hb
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

theorem zero_not_unique_reverse : ∃ a b c d : Nat,
    (a + b) % 2 = 0 ∧ (c + d) % 2 = 0 ∧ (a, b) ≠ (c, d) :=
  ⟨0, 0, 1, 1, by decide, by decide, by decide⟩
