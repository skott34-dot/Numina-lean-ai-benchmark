/-
  Edwards addition closure in ModP — Phase 1, Step 1, custom
  from-scratch, core-only Lean 4.35.0, Oct 24, 2026.
  NO Mathlib, NO `ring` tactic, NO `sorry`, no new axioms.

  What is proved here: for ModP points P, Q on the twisted
  Edwards curve -x^2 + y^2 = 1 + d*x^2*y^2 (a = -1, d the
  Ed25519 constant), with supplied ModP inverses of the two
  addition denominators, the Edwards sum is on the curve.
  The proof is by reflection with NuminaAuth/PolyNorm.lean:
  the cleared-denominator identity F = A*e1 + B*e2 (see below)
  is checked by the normaliser (`norm_F_cert`, by `rfl`),
  where e1, e2 are the two points' curve equations, and the
  certificate polynomials A, B were found by eliminating
  d*x^2*y^2 from F in Python (30 reduction steps, remainder 0,
  independently re-verified in Python before being written here).
  F itself has only 16 monomials; A and B have 15 each.

  What is NOT proved here: associativity (see the OPEN section
  at the end), primality, base-point order, general inverses.
  No private key, secret scalar value, or signature is created
  or disclosed.
-/

import NuminaAuth.PolyNorm
import NuminaAuth.Ed25519Curve

/- The normal-form check for the cleared identity below needs a
   larger recursion depth than the Lean default (the certificate
   expansion is ~60 monomials deep in sort/insert recursion). -/
set_option maxRecDepth 10000

namespace EdwardsClosure

open PolyNorm
open ModPField

/-- d, as a ModP element: the Ed25519 constant from Ed25519Curve. -/
def dModP : ModP := ModP.ofInt Ed25519Curve.edD

/-- Variables for a pair of points: x1, y1 for P, x2, y2 for Q,
    d for the curve constant. -/
def closureVars (x1 y1 x2 y2 : ModP) : V → ModP
  | V.x1 => x1
  | V.y1 => y1
  | V.x2 => x2
  | V.y2 => y2
  | V.d => dModP

/-- Variables for a single point, reusing x1, y1 as its coordinates. -/
def pointVars (x y : ModP) : V → ModP
  | V.x1 => x
  | V.y1 => y
  | V.x2 => ModP.zero
  | V.y2 => ModP.zero
  | V.d => dModP

/-- Edwards addition numerators / denominators, as expressions. -/
def nxExpr : Expr :=
  (Expr.add (Expr.mul (Expr.var V.x1) (Expr.var V.y2))
    (Expr.mul (Expr.var V.x2) (Expr.var V.y1)))

def nyExpr : Expr :=
  (Expr.add (Expr.mul (Expr.var V.y1) (Expr.var V.y2))
    (Expr.mul (Expr.var V.x1) (Expr.var V.x2)))

def tExpr : Expr :=
  (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x2))
    (Expr.mul (Expr.var V.y1) (Expr.var V.y2)))

def dxExpr : Expr :=
  (Expr.add (Expr.const ModP.one) (Expr.mul (Expr.var V.d) tExpr))

def dyExpr : Expr :=
  (Expr.add (Expr.const ModP.one)
    (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.var V.d) tExpr)))

/-- Cleared-denominator closure polynomial:
    F = -Nx^2*Dy^2 + Ny^2*Dx^2 - Dx^2*Dy^2 - d*Nx^2*Ny^2.
    F = 0 (with Dx, Dy invertible) is equivalent to the sum
    being on the curve; see `edwards_add_closure` below. -/
def fExpr : Expr :=
  (Expr.add
    (Expr.add
      (Expr.mul (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul nxExpr nxExpr))
        (Expr.mul dyExpr dyExpr))
      (Expr.mul (Expr.mul nyExpr nyExpr) (Expr.mul dxExpr dxExpr)))
    (Expr.add
      (Expr.mul (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul dxExpr dxExpr))
        (Expr.mul dyExpr dyExpr))
      (Expr.mul (Expr.const (ModP.ofInt (-1)))
        (Expr.mul (Expr.var V.d) (Expr.mul (Expr.mul nxExpr nxExpr) (Expr.mul nyExpr nyExpr))))))

/-- Curve equation for P, as a monomial-sum expression:
    e1 = -x1^2 + y1^2 - 1 - d*x1^2*y1^2. -/
def e1Expr : Expr :=
  (Expr.add
    (Expr.add
      (Expr.add
        (Expr.mul (Expr.const (ModP.ofInt (-1)))
          (Expr.mul (Expr.var V.x1) (Expr.var V.x1)))
        (Expr.mul (Expr.var V.y1) (Expr.var V.y1)))
      (Expr.const (ModP.ofInt (-1))))
    (Expr.mul (Expr.const (ModP.ofInt (-1)))
      (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1))
        (Expr.var V.y1)) (Expr.var V.y1)) (Expr.var V.d))))

/-- Curve equation for Q, as a monomial-sum expression:
    e2 = -x2^2 + y2^2 - 1 - d*x2^2*y2^2. -/
def e2Expr : Expr :=
  (Expr.add
    (Expr.add
      (Expr.add
        (Expr.mul (Expr.const (ModP.ofInt (-1)))
          (Expr.mul (Expr.var V.x2) (Expr.var V.x2)))
        (Expr.mul (Expr.var V.y2) (Expr.var V.y2)))
      (Expr.const (ModP.ofInt (-1))))
    (Expr.mul (Expr.const (ModP.ofInt (-1)))
      (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2))
        (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d))))

/-- The curve equation in sum form, with the association used in
    the closure derivation: (-x^2 + y^2) + (-1 + -d*x^2*y^2).
    This and e1Expr are the same polynomial, checked by the
    normaliser in `norm_sum_e1` below. -/
def sumExpr : Expr :=
  (Expr.add
    (Expr.add
      (Expr.mul (Expr.const (ModP.ofInt (-1)))
        (Expr.mul (Expr.var V.x1) (Expr.var V.x1)))
      (Expr.mul (Expr.var V.y1) (Expr.var V.y1)))
    (Expr.add
      (Expr.const (ModP.ofInt (-1)))
      (Expr.mul (Expr.const (ModP.ofInt (-1)))
        (Expr.mul (Expr.var V.d)
          (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1))
            (Expr.mul (Expr.var V.y1) (Expr.var V.y1)))))))

/-- Certificate polynomial A (15 monomials, see header). -/
def aExpr : Expr := (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y2) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.mul (Expr.const (ModP.ofInt (-4))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.const (ModP.ofInt (-2))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.const (ModP.ofInt 2)) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2))) (Expr.mul (Expr.const (ModP.ofInt (-2))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.const (ModP.ofInt (-2))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)) (Expr.var V.d)))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)) (Expr.var V.d))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)) (Expr.var V.d)))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.y1)) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)) (Expr.var V.d)) (Expr.var V.d)))

/-- Certificate polynomial B (15 monomials, see header). -/
def bExpr : Expr := (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.const (ModP.ofInt 1)) (Expr.mul (Expr.var V.y2) (Expr.var V.y2))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.var V.x2) (Expr.var V.x2)))) (Expr.mul (Expr.const (ModP.ofInt 2)) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2))) (Expr.mul (Expr.const (ModP.ofInt (-2))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.const (ModP.ofInt (-2))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.y1) (Expr.var V.y1)) (Expr.var V.y1)) (Expr.var V.y1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.y2)) (Expr.var V.y2))) (Expr.mul (Expr.const (ModP.ofInt (-1))) (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)))) (Expr.mul (Expr.const (ModP.ofInt 2)) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)))) (Expr.mul (Expr.const (ModP.ofInt 2)) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))) (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.var V.x1) (Expr.var V.x1)) (Expr.var V.x1)) (Expr.var V.x1)) (Expr.var V.x2)) (Expr.var V.x2)) (Expr.var V.y2)) (Expr.var V.y2)) (Expr.var V.d)))

/-- The sum form and the monomial form of the curve equation
    have the same normal form, by kernel computation. -/
theorem norm_sum_e1 : normExpr sumExpr = normExpr e1Expr := rfl

/-- The cleared identity F = A*e1 + B*e2, checked by the
    normaliser: both sides have the same normal form, by
    kernel computation. This is the degree-20 (in the original
    variables, with d counted) polynomial identity that was
    previously open; F itself has only 16 monomials. -/
theorem norm_F_cert :
    normExpr fExpr =
      normExpr (Expr.add (Expr.mul aExpr e1Expr) (Expr.mul bExpr e2Expr)) := rfl


/-- Sum form for Q, with x2, y2 in place of x1, y1. -/
def sumExpr2 : Expr :=
  (Expr.add
    (Expr.add
      (Expr.mul (Expr.const (ModP.ofInt (-1)))
        (Expr.mul (Expr.var V.x2) (Expr.var V.x2)))
      (Expr.mul (Expr.var V.y2) (Expr.var V.y2)))
    (Expr.add
      (Expr.const (ModP.ofInt (-1)))
      (Expr.mul (Expr.const (ModP.ofInt (-1)))
        (Expr.mul (Expr.var V.d)
          (Expr.mul (Expr.mul (Expr.var V.x2) (Expr.var V.x2))
            (Expr.mul (Expr.var V.y2) (Expr.var V.y2)))))))

/-- Same normal-form check, for Q's equation. -/
theorem norm_sum_e2 : normExpr sumExpr2 = normExpr e2Expr := rfl

/-- The Edwards addition values, as ModP expressions, matching
    the evaluation trees of nxExpr, nyExpr, tExpr, dxExpr, dyExpr. -/
def nxVal (x1 y1 x2 y2 : ModP) : ModP :=
  ModP.add (ModP.mul x1 y2) (ModP.mul x2 y1)

def nyVal (x1 y1 x2 y2 : ModP) : ModP :=
  ModP.add (ModP.mul y1 y2) (ModP.mul x1 x2)

def tVal (x1 y1 x2 y2 : ModP) : ModP :=
  ModP.mul (ModP.mul x1 x2) (ModP.mul y1 y2)

def dxVal (x1 y1 x2 y2 : ModP) : ModP :=
  ModP.add ModP.one (ModP.mul dModP (tVal x1 y1 x2 y2))

def dyVal (x1 y1 x2 y2 : ModP) : ModP :=
  ModP.add ModP.one
    (ModP.mul (ModP.ofInt (-1)) (ModP.mul dModP (tVal x1 y1 x2 y2)))

theorem eval_nx (x1 y1 x2 y2 : ModP) :
    evalExpr (closureVars x1 y1 x2 y2) nxExpr = nxVal x1 y1 x2 y2 := rfl

theorem eval_ny (x1 y1 x2 y2 : ModP) :
    evalExpr (closureVars x1 y1 x2 y2) nyExpr = nyVal x1 y1 x2 y2 := rfl

theorem eval_t (x1 y1 x2 y2 : ModP) :
    evalExpr (closureVars x1 y1 x2 y2) tExpr = tVal x1 y1 x2 y2 := rfl

theorem eval_dx (x1 y1 x2 y2 : ModP) :
    evalExpr (closureVars x1 y1 x2 y2) dxExpr = dxVal x1 y1 x2 y2 := rfl

theorem eval_dy (x1 y1 x2 y2 : ModP) :
    evalExpr (closureVars x1 y1 x2 y2) dyExpr = dyVal x1 y1 x2 y2 := rfl

/-- A ModP point is on the curve when the sum-form expression
    evaluates to zero for its coordinates. -/
def onCurveModP (x y : ModP) : Prop :=
  evalExpr (pointVars x y) sumExpr = ModP.zero

/-- The two points' curve equations, in closure variables. -/
theorem eval_e1_closure (x1 y1 x2 y2 : ModP) (hP : onCurveModP x1 y1) :
    evalExpr (closureVars x1 y1 x2 y2) e1Expr = ModP.zero := by
  calc evalExpr (closureVars x1 y1 x2 y2) e1Expr
      = evalExpr (closureVars x1 y1 x2 y2) sumExpr :=
        (eval_eq_of_norm_eq _ _ _ norm_sum_e1).symm
    _ = evalExpr (pointVars x1 y1) sumExpr := rfl
    _ = ModP.zero := hP

theorem eval_e2_closure (x1 y1 x2 y2 : ModP) (hQ : onCurveModP x2 y2) :
    evalExpr (closureVars x1 y1 x2 y2) e2Expr = ModP.zero := by
  calc evalExpr (closureVars x1 y1 x2 y2) e2Expr
      = evalExpr (closureVars x1 y1 x2 y2) sumExpr2 :=
        (eval_eq_of_norm_eq _ _ _ norm_sum_e2).symm
    _ = evalExpr (pointVars x2 y2) sumExpr := rfl
    _ = ModP.zero := hQ

/-- The cleared identity evaluates to zero for on-curve points. -/
theorem eval_f_zero (x1 y1 x2 y2 : ModP)
    (hP : onCurveModP x1 y1) (hQ : onCurveModP x2 y2) :
    evalExpr (closureVars x1 y1 x2 y2) fExpr = ModP.zero := by
  have hF : evalExpr (closureVars x1 y1 x2 y2) fExpr =
      evalExpr (closureVars x1 y1 x2 y2)
        (Expr.add (Expr.mul aExpr e1Expr) (Expr.mul bExpr e2Expr)) :=
    eval_eq_of_norm_eq _ _ _ norm_F_cert
  have he1 := eval_e1_closure x1 y1 x2 y2 hP
  have he2 := eval_e2_closure x1 y1 x2 y2 hQ
  rw [hF]
  simp [evalExpr, he1, he2, ModP.mul_zero_val, ModP.add_zero]

/-- (a*a)*(b*b) = (a*b)*(a*b). -/
theorem mul_sq_mul_sq (a b : ModP) :
    ModP.mul (ModP.mul a a) (ModP.mul b b) =
      ModP.mul (ModP.mul a b) (ModP.mul a b) :=
  (mul_mul_comm4 a b a b).symm

/-- If a*b = 1, then a^2 * b^2 = 1. -/
theorem inv_sq_one {a b : ModP} (h : ModP.mul a b = ModP.one) :
    ModP.mul (ModP.mul a a) (ModP.mul b b) = ModP.one := by
  calc ModP.mul (ModP.mul a a) (ModP.mul b b)
      = ModP.mul (ModP.mul a b) (ModP.mul a b) := mul_sq_mul_sq a b
    _ = ModP.mul ModP.one ModP.one := by rw [h]
    _ = ModP.one := ModP.mul_one ModP.one

/-- First cleared term, after multiplying by the inverse squares. -/
theorem mul_term1 (a b c d : ModP)
    (h : ModP.mul (ModP.mul b b) (ModP.mul d d) = ModP.one) :
    ModP.mul
      (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul b b))
      (ModP.mul (ModP.mul c c) (ModP.mul d d)) =
      ModP.mul (ModP.ofInt (-1)) (ModP.mul (ModP.mul a c) (ModP.mul a c)) := by
  calc ModP.mul
        (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul b b))
        (ModP.mul (ModP.mul c c) (ModP.mul d d))
      = ModP.mul
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c))
          (ModP.mul (ModP.mul b b) (ModP.mul d d)) :=
        mul_mul_comm4 _ _ _ _
    _ = ModP.mul
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c))
          ModP.one := by rw [h]
    _ = ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c) :=
        ModP.mul_one _
    _ = ModP.mul (ModP.ofInt (-1))
          (ModP.mul (ModP.mul a a) (ModP.mul c c)) :=
        ModP.mul_assoc _ _ _
    _ = ModP.mul (ModP.ofInt (-1))
          (ModP.mul (ModP.mul a c) (ModP.mul a c)) := by
        rw [mul_sq_mul_sq a c]

/-- Second cleared term, after multiplying by the inverse squares. -/
theorem mul_term2 (a b c d : ModP)
    (h : ModP.mul (ModP.mul b b) (ModP.mul c c) = ModP.one) :
    ModP.mul
      (ModP.mul (ModP.mul a a) (ModP.mul b b))
      (ModP.mul (ModP.mul c c) (ModP.mul d d)) =
      ModP.mul (ModP.mul a d) (ModP.mul a d) := by
  calc ModP.mul
        (ModP.mul (ModP.mul a a) (ModP.mul b b))
        (ModP.mul (ModP.mul c c) (ModP.mul d d))
      = ModP.mul
          (ModP.mul (ModP.mul a a) (ModP.mul d d))
          (ModP.mul (ModP.mul b b) (ModP.mul c c)) :=
        mul_mul_cross _ _ _ _
    _ = ModP.mul
          (ModP.mul (ModP.mul a d) (ModP.mul a d))
          (ModP.mul (ModP.mul b b) (ModP.mul c c)) := by
        rw [mul_sq_mul_sq a d]
    _ = ModP.mul (ModP.mul (ModP.mul a d) (ModP.mul a d)) ModP.one := by
        rw [h]
    _ = ModP.mul (ModP.mul a d) (ModP.mul a d) := ModP.mul_one _

/-- Third cleared term, after multiplying by the inverse squares. -/
theorem mul_term3 (a b c d : ModP)
    (h1 : ModP.mul (ModP.mul a a) (ModP.mul c c) = ModP.one)
    (h2 : ModP.mul (ModP.mul b b) (ModP.mul d d) = ModP.one) :
    ModP.mul
      (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul b b))
      (ModP.mul (ModP.mul c c) (ModP.mul d d)) =
      ModP.ofInt (-1) := by
  calc ModP.mul
        (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul b b))
        (ModP.mul (ModP.mul c c) (ModP.mul d d))
      = ModP.mul
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c))
          (ModP.mul (ModP.mul b b) (ModP.mul d d)) :=
        mul_mul_comm4 _ _ _ _
    _ = ModP.mul
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c))
          ModP.one := by rw [h2]
    _ = ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul a a)) (ModP.mul c c) :=
        ModP.mul_one _
    _ = ModP.mul (ModP.ofInt (-1))
          (ModP.mul (ModP.mul a a) (ModP.mul c c)) :=
        ModP.mul_assoc _ _ _
    _ = ModP.mul (ModP.ofInt (-1)) ModP.one := by rw [h1]
    _ = ModP.ofInt (-1) := ModP.mul_one _

/-- Edwards addition closure in ModP: for on-curve points P, Q,
    with supplied ModP inverses of the addition denominators,
    the Edwards sum (Nx * invX, Ny * invY) is on the curve.
    Denominators being invertible is a hypothesis, as in the
    existing code: general inverse existence is Phase 3, not
    claimed here. -/
theorem edwards_add_closure (x1 y1 x2 y2 invX invY : ModP)
    (hP : onCurveModP x1 y1) (hQ : onCurveModP x2 y2)
    (hInvX : ModP.mul (dxVal x1 y1 x2 y2) invX = ModP.one)
    (hInvY : ModP.mul (dyVal x1 y1 x2 y2) invY = ModP.one) :
    onCurveModP
      (ModP.mul (nxVal x1 y1 x2 y2) invX)
      (ModP.mul (nyVal x1 y1 x2 y2) invY) := by
  have hF0 := eval_f_zero x1 y1 x2 y2 hP hQ
  have hInvXsq : ModP.mul (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2))
      (ModP.mul invX invX) = ModP.one := inv_sq_one hInvX
  have hInvYsq : ModP.mul (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2))
      (ModP.mul invY invY) = ModP.one := inv_sq_one hInvY
  have hFexpr : evalExpr (closureVars x1 y1 x2 y2) fExpr =
      ModP.add
        (ModP.add
          (ModP.mul
            (ModP.mul (ModP.ofInt (-1))
              (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2)))
            (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
          (ModP.mul
            (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2))
            (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2))))
        (ModP.add
          (ModP.mul
            (ModP.mul (ModP.ofInt (-1))
              (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
            (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul dModP
              (ModP.mul
                (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
                (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))))) := rfl
  have hSumExpr : evalExpr
      (pointVars (ModP.mul (nxVal x1 y1 x2 y2) invX)
        (ModP.mul (nyVal x1 y1 x2 y2) invY)) sumExpr =
      ModP.add
        (ModP.add
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
              (ModP.mul (nxVal x1 y1 x2 y2) invX)))
          (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
            (ModP.mul (nyVal x1 y1 x2 y2) invY)))
        (ModP.add
          (ModP.ofInt (-1))
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul dModP
              (ModP.mul
                (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
                  (ModP.mul (nxVal x1 y1 x2 y2) invX))
                (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
                  (ModP.mul (nyVal x1 y1 x2 y2) invY)))))) := rfl
  have ht1 : ModP.mul
      (ModP.mul (ModP.mul (ModP.ofInt (-1))
        (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2)))
        (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      ModP.mul (ModP.ofInt (-1))
        (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
          (ModP.mul (nxVal x1 y1 x2 y2) invX)) :=
    mul_term1 (nxVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2) invX invY hInvYsq
  have ht2 : ModP.mul
      (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2))
        (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
        (ModP.mul (nyVal x1 y1 x2 y2) invY) :=
    mul_term2 (nyVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2) invX invY hInvXsq
  have ht3 : ModP.mul
      (ModP.mul (ModP.mul (ModP.ofInt (-1))
        (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
        (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      ModP.ofInt (-1) :=
    mul_term3 (dxVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2) invX invY hInvXsq hInvYsq
  have hS : ModP.mul
      (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
        (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      ModP.mul
        (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
          (ModP.mul (nxVal x1 y1 x2 y2) invX))
        (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
          (ModP.mul (nyVal x1 y1 x2 y2) invY)) := by
    calc ModP.mul
          (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
            (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))
          (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY))
        = ModP.mul
            (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
              (ModP.mul invX invX))
            (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2))
              (ModP.mul invY invY)) :=
          mul_mul_comm4 _ _ _ _
      _ = ModP.mul
            (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
              (ModP.mul (nxVal x1 y1 x2 y2) invX))
            (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
              (ModP.mul (nyVal x1 y1 x2 y2) invY)) := by
          rw [mul_sq_mul_sq (nxVal x1 y1 x2 y2) invX,
            mul_sq_mul_sq (nyVal x1 y1 x2 y2) invY]
  have ht4 : ModP.mul
      (ModP.mul (ModP.ofInt (-1))
        (ModP.mul dModP
          (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
            (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))))
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      ModP.mul (ModP.ofInt (-1))
        (ModP.mul dModP
          (ModP.mul (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
              (ModP.mul (nxVal x1 y1 x2 y2) invX))
            (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
              (ModP.mul (nyVal x1 y1 x2 y2) invY)))) := by
    calc ModP.mul
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul dModP
              (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
                (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))))
          (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY))
        = ModP.mul (ModP.ofInt (-1))
            (ModP.mul dModP
              (ModP.mul
                (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
                  (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))
                (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)))) := by
          simp only [ModP.mul_assoc]
        _ = ModP.mul (ModP.ofInt (-1))
            (ModP.mul dModP
              (ModP.mul
                (ModP.mul (ModP.mul (nxVal x1 y1 x2 y2) invX)
                  (ModP.mul (nxVal x1 y1 x2 y2) invX))
                (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) invY)
                  (ModP.mul (nyVal x1 y1 x2 y2) invY)))) := by
          rw [hS]
  have hMul : ModP.mul (evalExpr (closureVars x1 y1 x2 y2) fExpr)
      (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) =
      evalExpr
        (pointVars (ModP.mul (nxVal x1 y1 x2 y2) invX)
          (ModP.mul (nyVal x1 y1 x2 y2) invY)) sumExpr := by
    calc ModP.mul (evalExpr (closureVars x1 y1 x2 y2) fExpr)
          (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY))
        = ModP.mul
            (ModP.add
              (ModP.add
                (ModP.mul
                  (ModP.mul (ModP.ofInt (-1))
                    (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2)))
                  (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
                (ModP.mul
                  (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2))
                  (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2))))
              (ModP.add
                (ModP.mul
                  (ModP.mul (ModP.ofInt (-1))
                    (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
                  (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
                (ModP.mul (ModP.ofInt (-1))
                  (ModP.mul dModP
                    (ModP.mul
                      (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
                      (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))))))
            (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) := by
          rw [hFexpr]
      _ = ModP.add
            (ModP.add
              (ModP.mul
                (ModP.mul (ModP.mul (ModP.ofInt (-1))
                  (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2)))
                  (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
                (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)))
              (ModP.mul
                (ModP.mul (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2))
                  (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
                (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY))))
            (ModP.add
              (ModP.mul
                (ModP.mul (ModP.mul (ModP.ofInt (-1))
                  (ModP.mul (dxVal x1 y1 x2 y2) (dxVal x1 y1 x2 y2)))
                  (ModP.mul (dyVal x1 y1 x2 y2) (dyVal x1 y1 x2 y2)))
                (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)))
              (ModP.mul
                (ModP.mul (ModP.ofInt (-1))
                  (ModP.mul dModP
                    (ModP.mul
                      (ModP.mul (nxVal x1 y1 x2 y2) (nxVal x1 y1 x2 y2))
                      (ModP.mul (nyVal x1 y1 x2 y2) (nyVal x1 y1 x2 y2)))))
                (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)))) := by
          simp only [ModP.right_distrib]
      _ = evalExpr
            (pointVars (ModP.mul (nxVal x1 y1 x2 y2) invX)
              (ModP.mul (nyVal x1 y1 x2 y2) invY)) sumExpr := by
          rw [ht1, ht2, ht3, ht4, hSumExpr]
  show evalExpr
      (pointVars (ModP.mul (nxVal x1 y1 x2 y2) invX)
        (ModP.mul (nyVal x1 y1 x2 y2) invY)) sumExpr = ModP.zero
  calc evalExpr
        (pointVars (ModP.mul (nxVal x1 y1 x2 y2) invX)
          (ModP.mul (nyVal x1 y1 x2 y2) invY)) sumExpr
      = ModP.mul (evalExpr (closureVars x1 y1 x2 y2) fExpr)
          (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) := hMul.symm
    _ = ModP.mul ModP.zero
          (ModP.mul (ModP.mul invX invX) (ModP.mul invY invY)) := by
        rw [hF0]
    _ = ModP.zero := ModP.zero_mul _


/-
  OPEN — what is NOT proved here, with explicit reasons:

  Associativity of Edwards addition in ModP. ATTEMPTED
  computationally in this task, NOT proved in Lean. What was
  done: for points P, Q, R, the X- and Y-coordinate associativity
  identities (P+Q)+R = P+(Q+R), cleared of all denominators,
  were computed as polynomials in x1, y1, x2, y2, x3, y3, d
  (cross numerators: 48 terms, total degree 18, max d-degree 3)
  and reduced by the three curve equations e1, e2, e3 using
  the same d*x^2*y^2 elimination as for closure: both
  coordinates reduce to remainder 0, in 120 steps each, with
  certificate sizes 16 (for e1), 64 (for e2), 40 (for e3)
  monomials each — verified in Python, NOT in Lean. What
  would still be needed for a Lean proof: (1) the intermediate
  points S = P+Q and T = Q+R as ModP points, via
  edwards_add_closure above, with their denominator inverses
  as hypotheses; (2) SR and PT via closure again; (3) the
  coordinate equalities SR = PT, derived from the cleared
  identities by multiplying by the inverse squares of all
  eight denominators and rearranging, as in edwards_add_closure
  but with four denominators per coordinate and with the
  denominators of S and T themselves expressed in the original
  variables — a further large formalization (certificate side
  ~480 monomials before combining, against closure's ~120),
  not a single theorem, and NOT attempted in Lean here.
  Associativity is therefore OPEN, not claimed.

  Primality of p and of L, general field inverses, and
  base-point order remain OPEN exactly as in ModPField.lean
  and Ed25519Curve.lean; nothing in this file closes them.
  The Oracle in Basic.lean remains an oracle model, not
  replaced by this file.
-/

end EdwardsClosure
