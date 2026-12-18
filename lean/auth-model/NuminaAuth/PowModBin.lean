/-
  Verified binary square-and-multiply powmod — Phase 2, step 1,
  custom from-scratch, core-only Lean 4.35.0, Oct 24, 2026.
  NO Mathlib, NO `sorry`, no new axioms.

  Why this file exists: the existing ModPField.powMod recurses
  linearly on the exponent, so g^(p-1) cannot be computed that
  way for a 255-bit exponent (it would need ~2^255 steps).
  This file replaces it, for large exponents, with a binary
  loop that needs only ~255 squaring/multiplication steps:
  powModBinLoop processes one bit of the exponent per fuel
  step, squaring the base and multiplying the accumulator
  when the current bit is 1.

  What is PROVED here:
  * pow_mod_pow: ((a % primeP)^n) % primeP = (a^n) % primeP.
  * pow_base_sq: b^(2*k) = (b*b)^k.
  * powModBin_odd_eq / powModBin_even_eq: one binary step,
    odd and even, is correct mod primeP.
  * powModBinLoop_eq: if acc and base are already reduced
    mod primeP and e < 2^fuel, then
    powModBinLoop base acc e fuel = (acc * base^e) % primeP.
  * powModBin_eq: powModBin a n = (a^n) % primeP, for every
    a : Int and n : Nat, where powModBin a n runs the loop
    with fuel Nat.log2 n + 1 (enough bits for n, since
    n < 2^(Nat.log2 n + 1) for every n).
  * powModBin_eq_powMod: powModBin a n = ModPField.powMod a n,
    so the binary version agrees with the linear version
    proved in ModPField.lean.

  What is NOT proved here: primality of p or of L. This file
  is the verified powmod machinery a Pocklington / Lucas
  certificate would need; it is NOT itself a primality proof.
  See the OPEN section at the end, and the progress note
  ~/workspace/your_files/lean-crypto-formalization-progress-2026-10-24.md.
  No private key, secret scalar value, or signature is created
  or disclosed.
-/

import NuminaAuth.ModPField

namespace ModPField

/-- Reduction of a power: reducing the base first does not
    change the power mod primeP. -/
theorem pow_mod_pow (a : Int) (n : Nat) :
    ((a % primeP) ^ n) % primeP = (a ^ n) % primeP := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ]
      calc (((a % primeP) ^ n) * (a % primeP)) % primeP
          = ((((a % primeP) ^ n) % primeP) * (a % primeP)) % primeP :=
              (mod_mul_left primeP ((a % primeP) ^ n) (a % primeP)).symm
        _ = ((a ^ n) * (a % primeP)) % primeP := by
              rw [ih]
              exact mod_mul_left primeP (a ^ n) (a % primeP)
        _ = ((a ^ n) * a) % primeP := mod_mul_right primeP (a ^ n) a

/-- Squaring repeatedly: b^(2*k) = (b*b)^k. -/
theorem pow_base_sq (b : Int) (k : Nat) : b ^ (2 * k) = (b * b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h, Int.pow_add, ih]
      have h2 : b ^ 2 = b * b := by rw [Int.pow_succ, Int.pow_one]
      rw [h2, Int.pow_succ]

/-- One binary step, odd exponent bit: accumulating (acc*base)
    and squaring the base, for e2 bits remaining, gives
    acc * base^(2*e2+1) mod primeP. -/
theorem powModBin_odd_eq (base acc : Int) (e2 : Nat) :
    (((acc * base) % primeP) * (((base * base) % primeP) ^ e2)) % primeP
      = (acc * base ^ (2 * e2 + 1)) % primeP := by
  have hb : base ^ (2 * e2 + 1) = base * (base * base) ^ e2 := by
    calc base ^ (2 * e2 + 1)
        = base ^ (2 * e2) * base := Int.pow_succ _ _
      _ = (base * base) ^ e2 * base := by rw [pow_base_sq]
      _ = base * (base * base) ^ e2 := by rw [Int.mul_comm]
  calc (((acc * base) % primeP) * (((base * base) % primeP) ^ e2)) % primeP
      = (((acc * base) % primeP) * ((((base * base) % primeP) ^ e2) % primeP)) % primeP :=
          (mod_mul_right primeP ((acc * base) % primeP)
            (((base * base) % primeP) ^ e2)).symm
    _ = (((acc * base) % primeP) * (((base * base) ^ e2) % primeP)) % primeP := by
          rw [pow_mod_pow]
    _ = (((acc * base) % primeP) * ((base * base) ^ e2)) % primeP :=
          mod_mul_right primeP ((acc * base) % primeP) ((base * base) ^ e2)
    _ = ((acc * base) * ((base * base) ^ e2)) % primeP :=
          mod_mul_left primeP (acc * base) ((base * base) ^ e2)
    _ = (acc * (base * (base * base) ^ e2)) % primeP := by
          rw [Int.mul_assoc]
    _ = (acc * base ^ (2 * e2 + 1)) % primeP := by rw [hb]

/-- One binary step, even exponent bit: keeping acc and
    squaring the base, for e2 bits remaining, gives
    acc * base^(2*e2) mod primeP. -/
theorem powModBin_even_eq (base acc : Int) (e2 : Nat) :
    (acc * (((base * base) % primeP) ^ e2)) % primeP
      = (acc * base ^ (2 * e2)) % primeP := by
  calc (acc * (((base * base) % primeP) ^ e2)) % primeP
      = (acc * ((((base * base) % primeP) ^ e2) % primeP)) % primeP :=
          (mod_mul_right primeP acc (((base * base) % primeP) ^ e2)).symm
    _ = (acc * (((base * base) ^ e2) % primeP)) % primeP := by rw [pow_mod_pow]
    _ = (acc * ((base * base) ^ e2)) % primeP :=
          mod_mul_right primeP acc ((base * base) ^ e2)
    _ = (acc * base ^ (2 * e2)) % primeP := by rw [pow_base_sq]

/-- The binary loop: fuel steps, one exponent bit per step.
    The loop is structural on fuel, so it always terminates;
    correctness (below) needs fuel to hold all bits of e. -/
def powModBinLoop (base acc : Int) (e : Nat) : Nat -> Int
  | 0 => acc
  | k + 1 =>
      if e % 2 = 1 then
        powModBinLoop ((base * base) % primeP) ((acc * base) % primeP) (e / 2) k
      else
        powModBinLoop ((base * base) % primeP) acc (e / 2) k

/-- Loop correctness: with reduced acc and base, and enough
    fuel (e < 2^fuel), the loop returns (acc * base^e) % primeP. -/
theorem powModBinLoop_eq (fuel : Nat) :
    ∀ (base acc : Int) (e : Nat),
      acc % primeP = acc -> base % primeP = base -> e < 2 ^ fuel ->
      powModBinLoop base acc e fuel = (acc * base ^ e) % primeP := by
  induction fuel with
  | zero =>
      intro base acc e hacc _ hf
      have he : e = 0 := by
        have h1 : (2 : Nat) ^ 0 = 1 := by simp
        rw [h1] at hf
        omega
      subst he
      show acc = (acc * base ^ 0) % primeP
      rw [Int.pow_zero, Int.mul_one]
      exact hacc.symm
  | succ k ih =>
      intro base acc e hacc hbase hf
      have hfuel : e / 2 < 2 ^ k := by
        have hpow : (2 : Nat) ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
        omega
      have hbase2 : ((base * base) % primeP) % primeP = (base * base) % primeP :=
        Int.emod_emod _ _
      show (if e % 2 = 1 then
              powModBinLoop ((base * base) % primeP) ((acc * base) % primeP) (e / 2) k
            else
              powModBinLoop ((base * base) % primeP) acc (e / 2) k)
          = (acc * base ^ e) % primeP
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left hodd]
        have hacc2 : ((acc * base) % primeP) % primeP = (acc * base) % primeP :=
          Int.emod_emod _ _
        rw [ih ((base * base) % primeP) ((acc * base) % primeP) (e / 2)
              hacc2 hbase2 hfuel]
        have he2 : 2 * (e / 2) + 1 = e := by omega
        rw [powModBin_odd_eq base acc (e / 2)]
        rw [he2]
      · rw [ite_eq_right hodd]
        have hmod0 : e % 2 = 0 := by omega
        rw [ih ((base * base) % primeP) acc (e / 2) hacc hbase2 hfuel]
        have he2 : 2 * (e / 2) = e := by omega
        rw [powModBin_even_eq base acc (e / 2)]
        rw [he2]

/-- Enough fuel: every n satisfies n < 2^(Nat.log2 n + 1).
    (Nat.log2 n is the floor binary logarithm; for n = 0,
    log2 0 = 0 and 0 < 2^1.) -/
theorem lt_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

/-- Binary powmod: run the loop with the base reduced mod
    primeP and enough fuel. Reducing the base first is what
    makes the loop theorem apply directly (its hypotheses
    require reduced acc and base). -/
def powModBin (a : Int) (n : Nat) : Int :=
  powModBinLoop (a % primeP) 1 n (Nat.log2 n + 1)

/-- Binary powmod is correct: powModBin a n = (a^n) % primeP. -/
theorem powModBin_eq (a : Int) (n : Nat) :
    powModBin a n = (a ^ n) % primeP := by
  show powModBinLoop (a % primeP) 1 n (Nat.log2 n + 1) = (a ^ n) % primeP
  have h1 : (1 : Int) % primeP = 1 := by
    apply Int.emod_eq_of_lt (by decide) primeP_one_lt
  rw [powModBinLoop_eq (Nat.log2 n + 1) (a % primeP) 1 n h1
        (Int.emod_emod _ _) (lt_pow_log2_succ n)]
  rw [Int.one_mul, pow_mod_pow]

/-- The binary powmod agrees with the linear powMod. -/
theorem powModBin_eq_powMod (a : Int) (n : Nat) :
    powModBin a n = ModP.powMod a n := by
  rw [powModBin_eq, ModP.powMod_eq]

/-
  OPEN — what this file does NOT prove, with explicit reasons:

  1. Primality of p = 2^255 - 19, and of L. This file supplies
     the verified binary powmod a Pocklington / Lucas
     certificate would need, and nothing more. A certificate
     would additionally need: (a) the Pocklington / Lucas
     theorem itself in core-only Lean (multiplicative order
     mod n, order-divisibility, prime-power extraction, and
     the "order = n-1 forces n prime" argument — no such
     machinery exists in core Lean as used here, and it is a
     large separate formalization, not a consequence of a
     verified powmod); (b) a complete factorisation of p-1
     into primes with recursive primality certificates for
     every factor — blocked, see the progress note: p-1 =
     2^2 * 3 * 65147 * R71, but R71-1 = 2*3*353*57467*R63
     with R63 composite (externally) and unfactored, so the
     recursive chain is incomplete; (c) a witness g with
     g^(p-1) = 1 and g^((p-1)/q) ≠ 1 for every prime factor
     q — numerically g = 2 works for p (checked externally,
     and its Lean kernel checks are recorded in the progress
     note if they complete in reasonable time), but witness
     values alone do not prove primality without (a) and (b).
     For L the situation is worse: L-1 = 2^2 * 3 * 11 * R74
     with R74 composite (externally) and unfactored, so even
     the first factorisation step is incomplete. Primality
     of p and of L therefore remains OPEN, and is NOT claimed
     from RFC 8032 external knowledge, from sympy, or from
     witness computations in this file.
-/

end ModPField
