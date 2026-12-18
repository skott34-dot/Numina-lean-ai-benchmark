import NuminaAuth.ModPField

/-
  Ed25519 curve arithmetic — Step 1 of the Lean crypto formalization,
  Oct 24, 2026.

  Scope, honestly stated:
  * This file formalizes, in core-only Lean 4.35.0 (no Mathlib),
    the prime field parameter, the twisted Edwards equation, the
    identity point, negation, the RFC 8032 base point, the cofactor,
    and the Edwards point-addition *formula* with its identity laws.
  * What is PROVED here: prime value / parity, d and its inverse,
    identity on curve, negation preserves the curve, base point on
    curve (by concrete computation), base point y = 4/5 mod p,
    cofactor / prime-order arithmetic, addition-formula identity,
    commutativity, and negation laws, plus concrete doubling and
    negation instances for the base point (by computation).
  * What is NOT proved here, and remains OPEN: general addition
    closure (a sum of two on-curve points is on curve), associativity,
    primality of p, primality of L, order of the base point, and any
    SHA-512, signing, or verification fact. Those need field algebra /
    Fermat / scalar-multiplication machinery that is NOT available in
    core-only Lean (no `ring` tactic, no `Int.ModEq` library, no
    `ZMod` field instance — see the explicit OPEN section at the end
    of this file). They are NOT claimed here, and are NOT closed by
    adding Mathlib without the owner's explicit approval.
  * CORRECTION, Step 1b, Oct 24, 2026: the addition formula in the
    first version of this file used numY = y1*y2 - x1*x2. That is the
    a = 1 Edwards formula, NOT the a = -1 twisted formula for this
    curve. With that sign, doubling the base point and adding a point
    to its negation both FAIL to land on the curve / identity
    (checked in Python). The correct formula for a = -1 is
    numY = y1*y2 - a*x1*x2 = y1*y2 + x1*x2, fixed below, and
    verified by the concrete doubling / negation theorems below.
  * UPDATE, Step 1c, Oct 24, 2026: NuminaAuth/ModPField.lean now
    provides a custom core-only mod-p ring (ModP, add / mul /
    neg / sub, ring laws, conditional inverses, verified powMod),
    imported by this file. That removes the "no field library"
    blocker in the OPEN section below, but does NOT close
    general closure / associativity: those still need a ring
    normaliser for a degree-8 polynomial identity, which core
    Lean still does not provide — see ModPField.lean OPEN.
    This file's theorems themselves were NOT changed by that
    import, and Basic.lean Oracle theorems were NOT edited.
  * No `sorry`, no new axioms are introduced in this file. No private
    key, secret scalar value, or signature is created or disclosed.
    The secret scalar a is a *definition* (a = clamp(SHA-512(private
    key)[0:32])), not a value computed here; SHA-512 itself is Step 2.
  * Square is written as `sq x = x * x`, not `x ^ 2`, because core
    Lean does not provide the Mathlib `pow_two` lemma, and `x ^ 2`
    is not definitionally `x * x` in this core-only project.
-/

namespace Ed25519Curve

/-- The prime field characteristic: p = 2^255 - 19. -/
def primeP : Int := 2 ^ 255 - 19

/-- p, as a decimal literal, checked by computation. -/
theorem primeP_value :
    primeP = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  decide

/-- p is positive. -/
theorem primeP_pos : 0 < primeP := by decide

/-- p is odd. -/
theorem primeP_odd : primeP % 2 = 1 := by decide

/-- Numerator of d: d = -121665 / 121666 mod p. -/
def dNum : Int := -121665

/-- Denominator of d. -/
def dDen : Int := 121666

/-- d, as a field element mod p, computed in Python from
    d = (-121665 * 121666⁻¹) mod p, and checked below. -/
def edD : Int :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- The inverse of 121666 mod p, computed in Python. -/
def invDden : Int :=
  37095705934669439343138083508754565189542113879843219016388785533085940283556

/-- d * 121666 ≡ -121665 (mod p): d really is -121665/121666. -/
theorem edD_times_dDen :
    (edD * dDen) % primeP = (dNum) % primeP := by decide

/-- 121666 * its inverse ≡ 1 (mod p). -/
theorem invDden_times_dDen :
    (invDden * dDen) % primeP = 1 := by decide

/-- Square, as multiplication, to stay in core-only Lean. -/
def sq (x : Int) : Int := x * x

/-- Square of a negation. -/
theorem sq_neg (x : Int) : sq (-x) = sq x :=
  Int.neg_mul_neg x x

/-- A point is on the twisted Edwards curve when
    -x² + y² ≡ 1 + d·x²·y² (mod p), written with % so the
    statement is decidable by computation for concrete points. -/
def OnCurve (x y : Int) : Prop :=
  (-sq x + sq y) % primeP = (1 + edD * sq x * sq y) % primeP

/-- A curve point: coordinates plus a proof it is on the curve. -/
structure CurvePoint where
  x : Int
  y : Int
  onCurve : OnCurve x y

/-- The identity point (0, 1) is on the curve. -/
def identityPoint : CurvePoint :=
  ⟨0, 1, rfl⟩

/-- Negation: (-x, y). Negation preserves the curve, because
    (-x)² = x², proved above, and y is unchanged. -/
def negPoint (P : CurvePoint) : CurvePoint :=
  ⟨-P.x, P.y, by
    show (-sq (-P.x) + sq P.y) % primeP = (1 + edD * sq (-P.x) * sq P.y) % primeP
    rw [sq_neg]
    exact P.onCurve⟩

/-- Negation is an involution on coordinates. -/
theorem negPoint_negPoint (P : CurvePoint) :
    (negPoint (negPoint P)).x = P.x ∧ (negPoint (negPoint P)).y = P.y := by
  simp [negPoint]

/-- Negating the identity point leaves it unchanged. -/
theorem negPoint_identity : negPoint identityPoint = identityPoint := by
  rfl

/-- RFC 8032 base point, x coordinate.
    Corrected Oct 24, 2026: an earlier workspace summary gave a
    garbled x ending in ...6072, which does NOT satisfy the curve
    equation. The x below, ending in ...62202, is the even square
    root of (y²-1)/(d·y²+1) mod p for y = 4/5, and DOES satisfy it,
    checked by `basePoint_onCurve` below. -/
def basePointX : Int :=
  15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- RFC 8032 base point, y coordinate = 4/5 mod p. -/
def basePointY : Int :=
  46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- The base point is on the curve, by concrete computation. -/
theorem basePoint_onCurve : OnCurve basePointX basePointY := by
  show (-sq basePointX + sq basePointY) % primeP =
    (1 + edD * sq basePointX * sq basePointY) % primeP
  decide

/-- The base point, as a CurvePoint. -/
def basePoint : CurvePoint :=
  ⟨basePointX, basePointY, basePoint_onCurve⟩

/-- Base point y really is 4/5 mod p: y * 5 ≡ 4 (mod p). -/
theorem basePointY_four_fifths :
    (basePointY * 5) % primeP = 4 := by decide

/-- Base point x is even, as in the RFC 8032 compressed encoding
    (top bit / x-parity bit 0). -/
theorem basePointX_even : basePointX % 2 = 0 := by decide

/-- Base point x is nonzero. -/
theorem basePointX_ne_zero : basePointX ≠ 0 := by decide

/-- Cofactor of Edwards25519. -/
def cofactor : Nat := 8

/-- Prime subgroup order L = 2^252 + 27742317777372353535851937790883648493. -/
def primeOrderL : Nat :=
  2 ^ 252 + 27742317777372353535851937790883648493

/-- Full group order, as cofactor * prime order. -/
def groupOrder : Nat := cofactor * primeOrderL

/-- Group order, as a decimal literal, checked by computation. -/
theorem groupOrder_value :
    groupOrder = 57896044618658097711785492504343953926856930875039260848015607506283634007912 := by
  decide

/-- Trace t = groupOrder - (p + 1), checked by computation.
    The group order is NOT p+1; the difference is the trace. -/
def traceT : Nat := 221938542218978828286815502327069187962

/-- groupOrder = p + 1 + trace, checked by computation.
    This is an arithmetic identity about the *numbers*, not a
    proof that the curve has that group order — that order proof
    is OPEN (see header). -/
theorem groupOrder_eq_prime_plus_one_plus_trace :
    groupOrder = (2 ^ 255 - 19 : Nat) + 1 + traceT := by decide

/-- Cofactor is 8, by definition. -/
theorem cofactor_value : cofactor = 8 := rfl

/-- Edwards point-addition formula, in numerator / denominator form.
    For P = (x1, y1), Q = (x2, y2), on the twisted curve
    -x² + y² = 1 + d·x²·y², i.e. a = -1:
      denX = 1 + d·x1·x2·y1·y2
      denY = 1 - d·x1·x2·y1·y2
      numX = x1·y2 + x2·y1
      numY = y1·y2 - a·x1·x2 = y1·y2 + x1·x2
    With inverses invX, invY of denX, denY mod p, the sum would be
    (numX·invX mod p, numY·invY mod p). The inverses are parameters
    here: this file does NOT prove they exist for arbitrary P, Q in
    general — existence needs primality / Bezout, see OPEN below —
    and does NOT prove the sum is on curve in general — see OPEN
    below. It DOES prove formula-level symmetry, identity, negation,
    and concrete base-point doubling / negation, below. -/
def addDenX (x1 y1 x2 y2 : Int) : Int := 1 + edD * x1 * x2 * y1 * y2

def addDenY (x1 y1 x2 y2 : Int) : Int := 1 - edD * x1 * x2 * y1 * y2

def addNumX (x1 y1 x2 y2 : Int) : Int := x1 * y2 + x2 * y1

def addNumY (x1 y1 x2 y2 : Int) : Int := y1 * y2 + x1 * x2

/-- Addition with supplied inverses, as a plain pair of coordinates
    (not yet a CurvePoint — on-curve proof for the sum is OPEN). -/
def addWithInverses (P Q : CurvePoint) (invX invY : Int) : Int × Int :=
  (addNumX P.x P.y Q.x Q.y * invX, addNumY P.x P.y Q.x Q.y * invY)

/-- At the identity point, both denominators are 1. -/
theorem addDenoms_at_identity (P : CurvePoint) :
    addDenX P.x P.y 0 1 = 1 ∧ addDenY P.x P.y 0 1 = 1 := by
  simp [addDenX, addDenY]

/-- Addition-formula identity law, right: P + identity = P,
    with inverses 1, 1, by the formula. -/
theorem add_identity_right (P : CurvePoint) :
    addWithInverses P identityPoint 1 1 = (P.x, P.y) := by
  simp [addWithInverses, addNumX, addNumY, identityPoint]

/-- Addition-formula identity law, left: identity + P = P,
    with inverses 1, 1, by the formula. -/
theorem add_identity_left (P : CurvePoint) :
    addWithInverses identityPoint P 1 1 = (P.x, P.y) := by
  simp [addWithInverses, addNumX, addNumY, identityPoint]

/-- Addition with supplied inverses, reduced mod p. This is the
    form used for concrete on-curve checks: coordinates are taken
    mod p, so a sum is a residue pair, not an unbounded Int pair. -/
def addMod (P Q : CurvePoint) (invX invY : Int) : Int × Int :=
  ((addNumX P.x P.y Q.x Q.y * invX) % primeP,
   (addNumY P.x P.y Q.x Q.y * invY) % primeP)

/-- Numerator x is symmetric in P, Q. -/
theorem addNumX_comm (x1 y1 x2 y2 : Int) :
    addNumX x1 y1 x2 y2 = addNumX x2 y2 x1 y1 := by
  simp [addNumX, Int.add_comm]

/-- Numerator y is symmetric in P, Q. -/
theorem addNumY_comm (x1 y1 x2 y2 : Int) :
    addNumY x1 y1 x2 y2 = addNumY x2 y2 x1 y1 := by
  simp [addNumY, Int.add_comm, Int.mul_comm]

/-- Denominator x is symmetric in P, Q. -/
theorem addDenX_comm (x1 y1 x2 y2 : Int) :
    addDenX x1 y1 x2 y2 = addDenX x2 y2 x1 y1 := by
  simp [addDenX, Int.mul_comm, Int.mul_left_comm]

/-- Denominator y is symmetric in P, Q. -/
theorem addDenY_comm (x1 y1 x2 y2 : Int) :
    addDenY x1 y1 x2 y2 = addDenY x2 y2 x1 y1 := by
  simp [addDenY, Int.mul_comm, Int.mul_left_comm]

/-- Addition with supplied inverses is commutative, as a plain pair:
    the same inverses work for Q + P, because both denominators
    are symmetric (proved above). -/
theorem addWithInverses_comm (P Q : CurvePoint) (invX invY : Int) :
    addWithInverses P Q invX invY = addWithInverses Q P invX invY := by
  simp [addWithInverses, addNumX_comm, addNumY_comm]

/-- Addition mod p is commutative, with the same inverses. -/
theorem addMod_comm (P Q : CurvePoint) (invX invY : Int) :
    addMod P Q invX invY = addMod Q P invX invY := by
  simp [addMod, addNumX_comm, addNumY_comm]

/-- Negation, at the formula level: adding P to its negation has
    numerator x = 0, numerator y = y² - x², denominator y =
    1 + d·x²·y², exactly the curve equation's two sides. -/
theorem addNeg_num (P : CurvePoint) :
    addNumX P.x P.y (-P.x) P.y = 0 ∧
    addNumY P.x P.y (-P.x) P.y = P.y * P.y - P.x * P.x ∧
    addDenY P.x P.y (-P.x) P.y = 1 + edD * P.x * P.x * P.y * P.y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [addNumX, Int.neg_mul, Int.add_right_neg]
  · simp [addNumY, Int.mul_neg, Int.add_neg_eq_sub]
  · simp [addDenY, Int.mul_neg, Int.mul_comm, Int.mul_left_comm]

/-- Inverse law, mod p, under an inverse hypothesis: if invY is a
    modular inverse of the negation denominator, and P is on the
    curve, then P + (-P), computed mod p, is (0, 1). The inverse
    itself is NOT proved to exist here — it is a hypothesis, and
    its existence in general is OPEN below. -/
theorem addMod_neg_self (P : CurvePoint) (invX invY : Int)
    (hInvY : (addDenY P.x P.y (-P.x) P.y * invY) % primeP = 1) :
    addMod P (negPoint P) invX invY = (0, 1) := by
  have hNeg := addNeg_num P
  have hCurve := P.onCurve
  -- On-curve, in % form: (-x² + y²) % p = (1 + d·x²·y²) % p.
  -- The negation numerator y is y² - x², and the denominator y
  -- is 1 + d·x²·y², so they agree mod p up to the curve equation.
  have hNumY : (addNumY P.x P.y (-P.x) P.y) % primeP =
      (addDenY P.x P.y (-P.x) P.y) % primeP := by
    rw [hNeg.2.1, hNeg.2.2]
    -- Goal: (y*y - x*x) % p = (1 + edD*x*x*y*y) % p.
    -- From onCurve: (-(x*x) + y*y) % p = (1 + edD*x*x*y*y) % p,
    -- and y*y - x*x = -(x*x) + y*y as Ints.
    have hEq : P.y * P.y - P.x * P.x = - (P.x * P.x) + P.y * P.y := by
      exact Int.add_comm _ _
    have hCurve' : (- (P.x * P.x) + P.y * P.y) % primeP =
        (1 + edD * P.x * P.x * P.y * P.y) % primeP := by
      unfold OnCurve sq at hCurve
      have hRHS : (1 + edD * (P.x * P.x) * (P.y * P.y)) =
          (1 + edD * P.x * P.x * P.y * P.y) := by
        simp [Int.mul_comm, Int.mul_left_comm]
      rw [hRHS] at hCurve
      exact hCurve
    rw [hEq]
    exact hCurve'
  have hY : ((addNumY P.x P.y (-P.x) P.y * invY) % primeP) = 1 := by
    have h1 : (addNumY P.x P.y (-P.x) P.y * invY) % primeP =
        ((addNumY P.x P.y (-P.x) P.y % primeP) * (invY % primeP)) % primeP := by
      rw [Int.mul_emod]
    have h2 : (addDenY P.x P.y (-P.x) P.y * invY) % primeP =
        ((addDenY P.x P.y (-P.x) P.y % primeP) * (invY % primeP)) % primeP := by
      rw [Int.mul_emod]
    rw [h1, hNumY, ← h2]
    exact hInvY
  have hX : ((addNumX P.x P.y (-P.x) P.y * invX) % primeP) = 0 := by
    rw [hNeg.1]
    simp
  simp [addMod, negPoint, hX, hY]

/-- Modular inverse of the doubling denominator x, for the base
    point, computed in Python as denX⁻¹ mod p. -/
def doubleInvX : Int :=
  209325846291170943509691191589112255490563248687624486049616149279891676193

/-- Modular inverse of the doubling denominator y, for the base
    point, computed in Python as denY⁻¹ mod p. -/
def doubleInvY : Int :=
  23433485286344922975343343183309822149119477277686524097973672123823657291327

/-- Doubling the base point, with the corrected formula, lands on
    the curve, by concrete computation. With the OLD sign
    (numY = y1*y2 - x1*x2) this theorem FAILS — that is how the
    sign bug was caught. -/
theorem doubleBasePoint_onCurve :
    OnCurve
      ((addNumX basePointX basePointY basePointX basePointY * doubleInvX) % primeP)
      ((addNumY basePointX basePointY basePointX basePointY * doubleInvY) % primeP) := by
  show (-sq ((addNumX basePointX basePointY basePointX basePointY * doubleInvX) % primeP) +
        sq ((addNumY basePointX basePointY basePointX basePointY * doubleInvY) % primeP)) % primeP =
    (1 + edD * sq ((addNumX basePointX basePointY basePointX basePointY * doubleInvX) % primeP) *
      sq ((addNumY basePointX basePointY basePointX basePointY * doubleInvY) % primeP)) % primeP
  decide

/-- Doubling coordinates, for reference, by computation. -/
theorem doubleBasePoint_coords :
    addMod basePoint basePoint doubleInvX doubleInvY =
      (24727413235106541002554574571675588834622768167397638456726423682521233608206,
       15549675580280190176352668710449542251549572066445060580507079593062643049417) := by
  decide

/-- Modular inverse of the negation denominator y, for the base
    point, computed in Python as denY⁻¹ mod p for P + (-P). -/
def negBaseInvY : Int :=
  209325846291170943509691191589112255490563248687624486049616149279891676193

/-- Base point + its negation, mod p, is the identity, by concrete
    computation. This also follows from addMod_neg_self, given the
    inverse hypothesis, which holds for this concrete inverse. -/
theorem addMod_basePoint_neg_self :
    addMod basePoint (negPoint basePoint) 1 negBaseInvY = (0, 1) := by
  decide

/-- S = r + H·a, as an Int formula (secret scalar a is a parameter,
    never a value computed here; SHA-512 / H are Step 2). -/
def sigSInt (r H a : Int) : Int := r + H * a

/-- S = r + H·a, by definition. -/
theorem sigSInt_eq (r H a : Int) : sigSInt r H a = r + H * a := rfl

/-
  OPEN — Step 1 items that are NOT proved in core-only Lean, with
  explicit reasons, not by omission:

  1. General addition closure. To prove that the sum of two
     on-curve points is on curve, one must clear denominators
     (denX²·denY²) and prove a degree-8 polynomial identity in
     x1, y1, x2, y2, d, using both points' curve equations.
     Core-only Lean 4.35.0 has NO `ring` tactic (tested: "unknown
     tactic"), NO `Int.ModEq` library (tested: unknown constant),
     and NO `ZMod` field instance. Without a ring normaliser or a
     field library, that identity cannot be discharged by
     `decide` / `simp` / `rfl` for arbitrary points — it is a
     symbolic, not a concrete, identity. What would be needed:
     either (a) Mathlib, with its `ZMod`, `Field`, and `ring`
     machinery, added as a dependency with the owner's explicit
     approval, or (b) a custom, from-scratch ring / field library
     in this project, which is a large separate formalization, not
     a single theorem.

  2. Associativity of the group law. Same reason as (1), plus
     associativity needs closure first, and a triple-point
     polynomial identity of even higher degree. NOT proved, for
     the same core-only reason. Commutativity, identity, and
     negation ARE proved above, at the formula level — those do
     not need a ring normaliser, only symmetry / simp lemmas.

  3. Field inverses for arbitrary non-zero denominators.
     Existence of an inverse mod p for a ≠ 0 mod p needs either
     Bezout (gcd(a, p) = 1, with an explicit Bezout certificate)
     or Fermat's little theorem (a^(p-2) mod p), both of which
     need primality of p (see 4) and a verified powmod / gcd
     library, neither of which exists in core-only Lean as used
     here. This file therefore takes inverses as parameters /
     hypotheses (addWithInverses, addMod, addMod_neg_self), and
     supplies concrete inverses only for concrete points
     (doubleInvX/Y, negBaseInvY, invDden), verified by `decide`.
     A general inverse function is OPEN, not invented.

  4. Primality of p = 2^255 - 19, and of L.
     NOT provable by `decide` in this project: trial division up
     to √p ≈ 2^127 is computationally infeasible, and core Lean
     has no primality-certificate machinery. What would be needed:
     either Mathlib's `Nat.Prime` machinery, or a Pocklington /
     Lucas primality certificate with explicit witnesses
     (a primitive-root / factorisation of p-1, plus a verified
     binary powmod), proved in Lean. That certificate is NOT
     supplied here, and primality is NOT claimed on the basis of
     "p is a known prime in RFC 8032" — external knowledge is not
     a Lean proof.

  5. Order of the base point (= L). Needs, in order: a scalar
     multiplication definition (double-and-add, 252 steps),
     the full group law (see 1-2), primality of L (see 4), and
     a proof that L·B = identity and that no smaller positive
     divisor of L annihilates B. All of those prerequisites are
     OPEN above, so base-point order is OPEN, not proved.
     The numeric identity groupOrder = p + 1 + traceT, proved
     above, is an arithmetic identity about the *numbers*, not
     a proof that the curve has that group order.

  None of 1-5 is closed by this file, and none is closed by
  re-labelling the Oracle model as a proof. The Oracle in
  Basic.lean remains an oracle model, not replaced by this file.
-/

end Ed25519Curve
