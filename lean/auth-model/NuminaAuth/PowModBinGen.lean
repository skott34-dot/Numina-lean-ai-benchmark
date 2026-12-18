/-
  Verified binary square-and-multiply powmod, generic modulus
  — Phase 2, step 1 continued, custom from-scratch, core-only
  Lean 4.35.0, Oct 24, 2026. NO Mathlib, NO `sorry`, no new axioms.

  Why a generic version: PowModBin.lean proves binary powmod
  only mod primeP. A recursive Pocklington / Lucas certificate
  would need powmod mod other moduli too (mod R71, mod C35,
  and so on down the factor tree), so the same loop is proved
  here for an arbitrary modulus m, with the same proof pattern
  as PowModBin.lean (pow_base_sq and lt_pow_log2_succ are
  reused from there, not re-proved). The only extra hypothesis
  is 1 < m, which gives 1 % m = 1.

  What is PROVED here: pow_mod_pow_gen, powModBinGen_odd_eq,
  powModBinGen_even_eq, powModBinLoopGen_eq, powModBinGen_eq
  (powModBinGen m a n = (a^n) % m for 1 < m).

  What is NOT proved here: primality of any modulus. This is
  powmod machinery only; see PrimalityWitness.lean and the
  progress note for what a certificate would still need.
  No private key, secret scalar value, or signature is created
  or disclosed.
-/

import NuminaAuth.PowModBin

namespace ModPField

/-- Reduction of a power, generic modulus. -/
theorem pow_mod_pow_gen (m a : Int) (n : Nat) :
    ((a % m) ^ n) % m = (a ^ n) % m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ]
      calc (((a % m) ^ n) * (a % m)) % m
          = ((((a % m) ^ n) % m) * (a % m)) % m :=
              (mod_mul_left m ((a % m) ^ n) (a % m)).symm
        _ = ((a ^ n) * (a % m)) % m := by
              rw [ih]
              exact mod_mul_left m (a ^ n) (a % m)
        _ = ((a ^ n) * a) % m := mod_mul_right m (a ^ n) a

/-- One binary step, odd bit, generic modulus. -/
theorem powModBinGen_odd_eq (m base acc : Int) (e2 : Nat) :
    (((acc * base) % m) * (((base * base) % m) ^ e2)) % m
      = (acc * base ^ (2 * e2 + 1)) % m := by
  have hb : base ^ (2 * e2 + 1) = base * (base * base) ^ e2 := by
    calc base ^ (2 * e2 + 1)
        = base ^ (2 * e2) * base := Int.pow_succ _ _
      _ = (base * base) ^ e2 * base := by rw [pow_base_sq]
      _ = base * (base * base) ^ e2 := by rw [Int.mul_comm]
  calc (((acc * base) % m) * (((base * base) % m) ^ e2)) % m
      = (((acc * base) % m) * ((((base * base) % m) ^ e2) % m)) % m :=
          (mod_mul_right m ((acc * base) % m)
            (((base * base) % m) ^ e2)).symm
    _ = (((acc * base) % m) * (((base * base) ^ e2) % m)) % m := by
          rw [pow_mod_pow_gen]
    _ = (((acc * base) % m) * ((base * base) ^ e2)) % m :=
          mod_mul_right m ((acc * base) % m) ((base * base) ^ e2)
    _ = ((acc * base) * ((base * base) ^ e2)) % m :=
          mod_mul_left m (acc * base) ((base * base) ^ e2)
    _ = (acc * (base * (base * base) ^ e2)) % m := by
          rw [Int.mul_assoc]
    _ = (acc * base ^ (2 * e2 + 1)) % m := by rw [hb]

/-- One binary step, even bit, generic modulus. -/
theorem powModBinGen_even_eq (m base acc : Int) (e2 : Nat) :
    (acc * (((base * base) % m) ^ e2)) % m
      = (acc * base ^ (2 * e2)) % m := by
  calc (acc * (((base * base) % m) ^ e2)) % m
      = (acc * ((((base * base) % m) ^ e2) % m)) % m :=
          (mod_mul_right m acc (((base * base) % m) ^ e2)).symm
    _ = (acc * (((base * base) ^ e2) % m)) % m := by rw [pow_mod_pow_gen]
    _ = (acc * ((base * base) ^ e2)) % m :=
          mod_mul_right m acc ((base * base) ^ e2)
    _ = (acc * base ^ (2 * e2)) % m := by rw [pow_base_sq]

/-- The binary loop, generic modulus, structural on fuel. -/
def powModBinLoopGen (m base acc : Int) (e : Nat) : Nat -> Int
  | 0 => acc
  | k + 1 =>
      if e % 2 = 1 then
        powModBinLoopGen m ((base * base) % m) ((acc * base) % m) (e / 2) k
      else
        powModBinLoopGen m ((base * base) % m) acc (e / 2) k

/-- Loop correctness, generic modulus. -/
theorem powModBinLoopGen_eq (m : Int) (fuel : Nat) :
    ∀ (base acc : Int) (e : Nat),
      acc % m = acc -> base % m = base -> e < 2 ^ fuel ->
      powModBinLoopGen m base acc e fuel = (acc * base ^ e) % m := by
  induction fuel with
  | zero =>
      intro base acc e hacc _ hf
      have he : e = 0 := by
        have h1 : (2 : Nat) ^ 0 = 1 := by simp
        rw [h1] at hf
        omega
      subst he
      show acc = (acc * base ^ 0) % m
      rw [Int.pow_zero, Int.mul_one]
      exact hacc.symm
  | succ k ih =>
      intro base acc e hacc hbase hf
      have hfuel : e / 2 < 2 ^ k := by
        have hpow : (2 : Nat) ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
        omega
      have hbase2 : ((base * base) % m) % m = (base * base) % m :=
        Int.emod_emod _ _
      show (if e % 2 = 1 then
              powModBinLoopGen m ((base * base) % m) ((acc * base) % m) (e / 2) k
            else
              powModBinLoopGen m ((base * base) % m) acc (e / 2) k)
          = (acc * base ^ e) % m
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left hodd]
        have hacc2 : ((acc * base) % m) % m = (acc * base) % m :=
          Int.emod_emod _ _
        rw [ih ((base * base) % m) ((acc * base) % m) (e / 2)
              hacc2 hbase2 hfuel]
        have he2 : 2 * (e / 2) + 1 = e := by omega
        rw [powModBinGen_odd_eq m base acc (e / 2)]
        rw [he2]
      · rw [ite_eq_right hodd]
        have hmod0 : e % 2 = 0 := by omega
        rw [ih ((base * base) % m) acc (e / 2) hacc hbase2 hfuel]
        have he2 : 2 * (e / 2) = e := by omega
        rw [powModBinGen_even_eq m base acc (e / 2)]
        rw [he2]

/-- Binary powmod, generic modulus, with the base reduced first. -/
def powModBinGen (m a : Int) (n : Nat) : Int :=
  powModBinLoopGen m (a % m) 1 n (Nat.log2 n + 1)

/-- Binary powmod is correct, generic modulus, for 1 < m. -/
theorem powModBinGen_eq (m a : Int) (hm : 1 < m) (n : Nat) :
    powModBinGen m a n = (a ^ n) % m := by
  show powModBinLoopGen m (a % m) 1 n (Nat.log2 n + 1) = (a ^ n) % m
  have h1 : (1 : Int) % m = 1 := Int.emod_eq_of_lt (by decide) hm
  rw [powModBinLoopGen_eq m (Nat.log2 n + 1) (a % m) 1 n h1
        (Int.emod_emod _ _) (lt_pow_log2_succ n)]
  rw [Int.one_mul, pow_mod_pow_gen]

end ModPField
