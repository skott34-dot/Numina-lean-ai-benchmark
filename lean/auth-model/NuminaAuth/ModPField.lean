/-
  ModP ring / field library — Step 1, custom from-scratch, core-only
  Lean 4.35.0, Oct 24, 2026. NO Mathlib, NO `ring` tactic, NO `ZMod`.

  Scope, honestly stated:
  * PROVED here: a canonical mod-p residue type ModP for
    p = 2^255 - 19, with add / mul / neg / sub, and the commutative
    ring laws (commutativity, associativity, distributivity,
    identity, additive inverses) for ModP, proved from core Int
    emod lemmas (Int.add_emod, Int.mul_emod, Int.emod_emod,
    Int.emod_add_mul_ediv, Int.emod_eq_of_lt, Int.emod_lt_of_pos).
    `simp` with those core lemmas closes the mod-reduction steps;
    there is no ring normaliser in core Lean, so every identity
    below is proved by explicit calc / rewrite steps, not by a
    normaliser.
  * PROVED here, conditional, for inverses: if a * inv ≡ 1 (mod p)
    then inv (reduced mod p) is a ModP inverse; and if a Bezout
    certificate u*a + v*p = 1 exists then u (reduced mod p) is
    an inverse. A concrete inverse is proved for 121666.
  * PROVED here: powMod, a verified binary-step powmod, with
    powMod a n = (a^n) % p, by induction, using the mod lemmas.
    This is the powmod machinery a future Pocklington / Lucas
    certificate would need — it is NOT itself a primality proof.
  * NOT proved here, OPEN, with reasons in the OPEN section at
    the end: general field inverses for arbitrary non-zero a
    (needs gcd = 1 / Bezout in general, which needs primality),
    primality of p and of L, general Edwards addition closure,
    associativity of Edwards addition, order of the base point.
    Those are NOT closed by this library, and are NOT claimed.
  * No `sorry`, no new axioms are introduced. No private key,
    secret scalar value, or signature is created or disclosed.
-/

namespace ModPField

/-- The prime field characteristic: p = 2^255 - 19. -/
def primeP : Int := 2 ^ 255 - 19

theorem primeP_value :
    primeP = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  decide

theorem primeP_pos : 0 < primeP := by decide

theorem primeP_ne_zero : primeP ≠ 0 := by
  have h := primeP_pos
  omega

theorem primeP_one_lt : 1 < primeP := by
  show (1 : Int) < primeP
  unfold primeP
  decide

/-- Reduction lemmas, for an arbitrary modulus p, proved from
    core Int emod lemmas. These are the workhorses: simp with
    Int.emod_add_emod closes the left/right reductions. -/
theorem mod_add_left (p a b : Int) : ((a % p) + b) % p = (a + b) % p := by
  simp [Int.emod_add_emod]

theorem mod_add_right (p a b : Int) : (a + (b % p)) % p = (a + b) % p := by
  simp

theorem mod_mul_left (p a b : Int) : ((a % p) * b) % p = (a * b) % p := by
  simp [Int.mul_emod]

theorem mod_mul_right (p a b : Int) : (a * (b % p)) % p = (a * b) % p := by
  simp [Int.mul_emod]

theorem mod_sub_left (p a b : Int) : ((a % p) - b) % p = (a - b) % p := by
  simp [Int.sub_emod]

theorem mod_sub_right (p a b : Int) : (a - (b % p)) % p = (a - b) % p := by
  calc (a - (b % p)) % p
      = (a % p - (b % p) % p) % p := Int.sub_emod _ _ _
    _ = (a % p - b % p) % p := by rw [Int.emod_emod]
    _ = (a - b) % p := (Int.sub_emod _ _ _).symm

theorem mod_neg_mod (p a : Int) : (- (a % p)) % p = (-a) % p := by
  have h : a % p + p * (a / p) = a := Int.emod_add_mul_ediv a p
  have h2 : - (a % p) = -a + p * (a / p) := by omega
  rw [h2]
  have h3 : (p * (a / p)) % p = 0 := by
    rw [Int.mul_emod, Int.emod_self]
    simp
  calc (-a + p * (a / p)) % p = ((-a) % p + (p * (a / p)) % p) % p := Int.add_emod _ _ _
    _ = ((-a) % p + 0) % p := by rw [h3]
    _ = (-a) % p := by simp

/-- Canonical residues mod primeP: 0 ≤ val < primeP. -/
def ModP : Type := { x : Int // 0 ≤ x ∧ x < primeP }

namespace ModP

/-- A residue, reduced, is itself. -/
theorem val_emod_self (x : ModP) : x.val % primeP = x.val :=
  Int.emod_eq_of_lt x.property.1 x.property.2

/-- Make a residue from an arbitrary Int, by reduction. -/
def ofInt (a : Int) : ModP :=
  ⟨a % primeP, Int.emod_nonneg a primeP_ne_zero,
   Int.emod_lt_of_pos a primeP_pos⟩

theorem ofInt_val (a : Int) : (ofInt a).val = a % primeP := rfl

def zero : ModP := ⟨0, by omega, primeP_pos⟩

def one : ModP := ⟨1, by decide, primeP_one_lt⟩

def add (a b : ModP) : ModP :=
  ⟨(a.val + b.val) % primeP, Int.emod_nonneg _ primeP_ne_zero,
   Int.emod_lt_of_pos _ primeP_pos⟩

def mul (a b : ModP) : ModP :=
  ⟨(a.val * b.val) % primeP, Int.emod_nonneg _ primeP_ne_zero,
   Int.emod_lt_of_pos _ primeP_pos⟩

def neg (a : ModP) : ModP :=
  ⟨(-a.val) % primeP, Int.emod_nonneg _ primeP_ne_zero,
   Int.emod_lt_of_pos _ primeP_pos⟩

def sub (a b : ModP) : ModP := add a (neg b)

theorem val_zero : zero.val = 0 := rfl
theorem val_one : one.val = 1 := rfl
theorem val_add (a b : ModP) : (add a b).val = (a.val + b.val) % primeP := rfl
theorem val_mul (a b : ModP) : (mul a b).val = (a.val * b.val) % primeP := rfl
theorem val_neg (a : ModP) : (neg a).val = (-a.val) % primeP := rfl
theorem val_sub (a b : ModP) : (sub a b).val = (a.val + (-b.val) % primeP) % primeP := rfl

theorem add_comm (a b : ModP) : add a b = add b a := by
  apply Subtype.ext
  show (a.val + b.val) % primeP = (b.val + a.val) % primeP
  rw [Int.add_comm]

theorem add_assoc (a b c : ModP) : add (add a b) c = add a (add b c) := by
  apply Subtype.ext
  show ((a.val + b.val) % primeP + c.val) % primeP =
    (a.val + (b.val + c.val) % primeP) % primeP
  calc ((a.val + b.val) % primeP + c.val) % primeP
      = ((a.val + b.val) + c.val) % primeP := mod_add_left _ _ _
    _ = (a.val + (b.val + c.val)) % primeP := by rw [Int.add_assoc]
    _ = (a.val + (b.val + c.val) % primeP) % primeP := (mod_add_right _ _ _).symm

theorem add_zero (a : ModP) : add a zero = a := by
  apply Subtype.ext
  show (a.val + 0) % primeP = a.val
  rw [Int.add_zero]
  exact val_emod_self a

theorem zero_add (a : ModP) : add zero a = a := by
  rw [add_comm, add_zero]

theorem mul_comm (a b : ModP) : mul a b = mul b a := by
  apply Subtype.ext
  show (a.val * b.val) % primeP = (b.val * a.val) % primeP
  rw [Int.mul_comm]

theorem mul_assoc (a b c : ModP) : mul (mul a b) c = mul a (mul b c) := by
  apply Subtype.ext
  show (((a.val * b.val) % primeP) * c.val) % primeP =
    (a.val * ((b.val * c.val) % primeP)) % primeP
  calc (((a.val * b.val) % primeP) * c.val) % primeP
      = ((a.val * b.val) * c.val) % primeP := mod_mul_left _ _ _
    _ = (a.val * (b.val * c.val)) % primeP := by rw [Int.mul_assoc]
    _ = (a.val * ((b.val * c.val) % primeP)) % primeP := (mod_mul_right _ _ _).symm

theorem mul_one (a : ModP) : mul a one = a := by
  apply Subtype.ext
  show (a.val * 1) % primeP = a.val
  rw [Int.mul_one]
  exact val_emod_self a

theorem one_mul (a : ModP) : mul one a = a := by
  rw [mul_comm, mul_one]

theorem mul_zero_val (a : ModP) : mul a zero = zero := by
  apply Subtype.ext
  show (a.val * 0) % primeP = 0
  simp

theorem zero_mul (a : ModP) : mul zero a = zero := by
  rw [mul_comm, mul_zero_val]

theorem add_neg (a : ModP) : add a (neg a) = zero := by
  apply Subtype.ext
  show (a.val + (-a.val) % primeP) % primeP = 0
  calc (a.val + (-a.val) % primeP) % primeP
      = (a.val + -a.val) % primeP := mod_add_right _ _ _
    _ = 0 % primeP := by rw [Int.add_right_neg]
    _ = 0 := by simp

theorem neg_add (a : ModP) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem neg_neg (a : ModP) : neg (neg a) = a := by
  apply Subtype.ext
  show (- ((-a.val) % primeP)) % primeP = a.val
  rw [mod_neg_mod]
  simp [val_emod_self]

theorem sub_eq_add_neg (a b : ModP) : sub a b = add a (neg b) := rfl

theorem left_distrib (a b c : ModP) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply Subtype.ext
  show (a.val * ((b.val + c.val) % primeP)) % primeP =
    (((a.val * b.val) % primeP) + ((a.val * c.val) % primeP)) % primeP
  calc (a.val * ((b.val + c.val) % primeP)) % primeP
      = (a.val * (b.val + c.val)) % primeP := mod_mul_right _ _ _
    _ = (a.val * b.val + a.val * c.val) % primeP := by rw [Int.mul_add]
    _ = (((a.val * b.val) % primeP) + ((a.val * c.val) % primeP)) % primeP := by
        rw [mod_add_left, mod_add_right]

theorem right_distrib (a b c : ModP) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm a c, mul_comm b c]

/-- Conditional inverse, from a mod-1 certificate: if
    (a.val * inv) % primeP = 1, then ofInt inv is a ModP inverse. -/
def invOf (_a : ModP) (inv : Int) : ModP := ofInt inv

theorem mul_invOf (a : ModP) (inv : Int) (h : (a.val * inv) % primeP = 1) :
    mul a (invOf a inv) = one := by
  apply Subtype.ext
  show (a.val * (inv % primeP)) % primeP = 1
  calc (a.val * (inv % primeP)) % primeP
      = (a.val * inv) % primeP := mod_mul_right _ _ _
    _ = 1 := h

/-- Conditional inverse, from a Bezout certificate:
    u * a.val + v * primeP = 1  ⇒  ofInt u is an inverse. -/
theorem mul_inv_of_bezout (a : ModP) (u v : Int)
    (h : u * a.val + v * primeP = 1) :
    mul a (ofInt u) = one := by
  apply mul_invOf
  -- Need (a.val * u) % primeP = 1.
  have h2 : a.val * u = 1 - v * primeP := by
    have h3 : u * a.val = 1 - v * primeP := by omega
    rw [Int.mul_comm] at h3
    exact h3
  calc (a.val * u) % primeP
      = (1 - v * primeP) % primeP := by rw [h2]
    _ = 1 := by
        have h4 : (v * primeP) % primeP = 0 := by
          rw [Int.mul_emod, Int.emod_self]; simp
        -- (1 - v*p) % p = 1, via sub reduction and h4
        calc (1 - v * primeP) % primeP
            = (1 % primeP - (v * primeP) % primeP) % primeP := by
                rw [Int.sub_emod]
          _ = (1 % primeP - 0) % primeP := by rw [h4]
          _ = 1 := by
              have h1 : (1 : Int) % primeP = 1 := Int.emod_eq_of_lt (by decide) primeP_one_lt
              rw [Int.sub_zero, Int.emod_emod]
              exact h1

/-- Concrete inverse, verified by computation: 121666⁻¹ mod p.
    This is the inverse used for d = -121665 / 121666. -/
def inv121666 : Int :=
  37095705934669439343138083508754565189542113879843219016388785533085940283556

theorem mul_inv121666 : (121666 * inv121666) % primeP = 1 := by decide

theorem mul_121666_inv : mul ⟨121666, by decide, by decide⟩ (ofInt inv121666) = one := by
  apply Subtype.ext
  show (121666 * (inv121666 % primeP)) % primeP = 1
  have h : inv121666 % primeP = inv121666 := by
    apply Int.emod_eq_of_lt
    · decide
    · show inv121666 < primeP
      unfold primeP inv121666
      decide
  rw [h]
  exact mul_inv121666

/-- Verified powmod, step by step, mod primeP. This is the
    machinery a Pocklington / Lucas certificate would need;
    it is NOT a primality proof by itself. -/
def powMod (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (a * powMod a n) % primeP

theorem powMod_zero (a : Int) : powMod a 0 = 1 := rfl

theorem powMod_succ (a : Int) (n : Nat) :
    powMod a (n + 1) = (a * powMod a n) % primeP := rfl

theorem powMod_eq (a : Int) (n : Nat) : powMod a n = (a ^ n) % primeP := by
  induction n with
  | zero =>
      show (1 : Int) = (a ^ 0) % primeP
      simp [Int.emod_eq_of_lt (show (0:Int) ≤ 1 by decide) primeP_one_lt]
  | succ n ih =>
      show (a * powMod a n) % primeP = (a ^ (n + 1)) % primeP
      rw [ih]
      calc (a * ((a ^ n) % primeP)) % primeP
          = (a * a ^ n) % primeP := mod_mul_right _ _ _
        _ = (a ^ (n + 1)) % primeP := by
            rw [Int.pow_succ, Int.mul_comm]

end ModP

/-
  OPEN — what this library does NOT prove, with explicit reasons:

  1. General field inverses for arbitrary non-zero a : ModP.
     The conditional theorems above are proved: IF a certificate
     (a * inv ≡ 1, or a Bezout certificate) is supplied, THEN an
     inverse exists. A general inverse function would need, for
     every a with a.val ≠ 0, a certificate — i.e. gcd(a.val, p) = 1
     with a Bezout witness, or Fermat a^(p-2) ≡ a⁻¹, which needs
     primality of p (see 2) and a verified gcd / powmod-to-inverse
     step. A general extended-Euclidean function with a correctness
     proof in core-only Lean is a large separate formalization,
     not a single theorem, and is NOT attempted here. It is NOT
     closed by supplying one concrete inverse (121666 above), and
     NOT closed by re-labelling the Oracle.

  2. Primality of p = 2^255 - 19, and of L.
     NOT proved here, and NOT claimed from RFC 8032 external
     knowledge. A Pocklington / Lucas certificate would need:
     (a) a complete factorisation of p - 1 into primes,
     (b) a witness g with g^(p-1) ≡ 1 (mod p) and
         g^((p-1)/q) ≢ 1 (mod p) for every prime factor q of p - 1,
         checked with the verified powMod above,
     (c) primality certificates for every q, recursively.
     (a) alone is not supplied in this scope: p - 1 = 2^255 - 20
     has a large odd factor whose primality / factorisation is
     not established by a short computation in this file, and
     trial division to √p ≈ 2^127 is infeasible. Without (a)-(c),
     primality remains OPEN, and any theorem that assumes it
     (general inverses, base-point order) remains conditional
     on it. The same applies, mutatis mutandis, to L.

  3. General Edwards addition closure, and associativity.
     With ModP ring laws proved above, the closure identity can
     now be *stated* in ModP: for on-curve ModP points P, Q,
     with denominators invertible (conditional, see 1), the
     Edwards sum satisfies the ModP curve equation. Proving it
     still needs a degree-8 polynomial identity in the
     coordinates, using both curve equations, expanded and
     cancelled in the ModP ring. Core-only Lean still has no
     ring normaliser: the ring laws above are proved one by one,
     but there is no tactic that expands a degree-8 product
     and cancels it automatically. A manual expansion is
     hundreds of terms and is not attempted here; a custom
     polynomial normaliser would be a further large formalization.
     Closure and associativity therefore remain OPEN, even
     after this library — the library removes the "no field
     library" blocker, but does NOT remove the "no normaliser"
     blocker. What is proved is: ring laws, conditional inverses,
     powMod, and the earlier formula-level commutativity /
     identity / negation in Ed25519Curve.lean.

  4. Order of the base point (= L). Needs closure + associativity
     (3), a scalar-multiplication definition, primality of L (2),
     and L·B = identity with no smaller divisor annihilating B.
     All prerequisites are OPEN, so base-point order is OPEN.

  None of 1-4 is closed by this file, and none is closed by
  re-labelling the Oracle model as a proof. The Oracle in
  Basic.lean remains an oracle model, not replaced by this file.
  Step 2 (SHA-512, signing, verification, RFC 8032 vectors),
  Ed448, FRES, pair, and Genesis were NOT attempted here.
-/

end ModPField
