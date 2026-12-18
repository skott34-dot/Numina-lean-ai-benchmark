/-
  Edwards addition associativity in ModP, proof part — Phase 1,
  associativity, custom from-scratch, core-only Lean 4.35.0,
  Oct 24, 2026. NO Mathlib, NO `ring` tactic, NO `sorry`, no new
  axioms.

  This file imports NuminaAuth/EdwardsAssoc.lean for the cleared
  identities (norm_Fx_cert, norm_Fy_cert) and proves, from them
  plus edwards_add_closure, that SR = (P+Q)+R equals
  PT = P+(Q+R) in both coordinates, under supplied inverses of
  all eight addition denominators. See edwards_add_assoc below.
  No private key, secret scalar value, or signature is created
  or disclosed.
-/

import NuminaAuth.EdwardsAssoc

namespace EdwardsAssocProof

open EdwardsAssoc
open PolyNorm7
open ModPField

/-- Value-level Edwards numerators / denominators for P+Q, Q+R,
    reusing EdwardsClosure's value definitions. -/
def nx12Val (x1 y1 x2 y2 : ModP) : ModP := EdwardsClosure.nxVal x1 y1 x2 y2
def ny12Val (x1 y1 x2 y2 : ModP) : ModP := EdwardsClosure.nyVal x1 y1 x2 y2
def dx12Val (x1 y1 x2 y2 : ModP) : ModP := EdwardsClosure.dxVal x1 y1 x2 y2
def dy12Val (x1 y1 x2 y2 : ModP) : ModP := EdwardsClosure.dyVal x1 y1 x2 y2
def nx23Val (x2 y2 x3 y3 : ModP) : ModP := EdwardsClosure.nxVal x2 y2 x3 y3
def ny23Val (x2 y2 x3 y3 : ModP) : ModP := EdwardsClosure.nyVal x2 y2 x3 y3
def dx23Val (x2 y2 x3 y3 : ModP) : ModP := EdwardsClosure.dxVal x2 y2 x3 y3
def dy23Val (x2 y2 x3 y3 : ModP) : ModP := EdwardsClosure.dyVal x2 y2 x3 y3

/-- Cleared numerators / denominators, value level, associations
    chosen to match the Expr trees in EdwardsAssoc, so the eval
    lemmas below hold by rfl. -/
def a1xVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (ModP.mul (nx12Val x1 y1 x2 y2) y3) (dy12Val x1 y1 x2 y2))
    (ModP.mul (ModP.mul x3 (ny12Val x1 y1 x2 y2)) (dx12Val x1 y1 x2 y2))

def b1xVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2))
    (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP (nx12Val x1 y1 x2 y2))
      x3) (ny12Val x1 y1 x2 y2)) y3)

def a1yVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (ModP.mul (ny12Val x1 y1 x2 y2) y3) (dx12Val x1 y1 x2 y2))
    (ModP.mul (ModP.mul (nx12Val x1 y1 x2 y2) x3) (dy12Val x1 y1 x2 y2))

def b1yVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2))
    (ModP.mul (ModP.ofInt (-1))
      (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP (nx12Val x1 y1 x2 y2))
        x3) (ny12Val x1 y1 x2 y2)) y3))

def a2xVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (ModP.mul x1 (ny23Val x2 y2 x3 y3)) (dx23Val x2 y2 x3 y3))
    (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) y1) (dy23Val x2 y2 x3 y3))

def b2xVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3))
    (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP x1)
      (nx23Val x2 y2 x3 y3)) y1) (ny23Val x2 y2 x3 y3))

def a2yVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (ModP.mul y1 (ny23Val x2 y2 x3 y3)) (dx23Val x2 y2 x3 y3))
    (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) x1) (dy23Val x2 y2 x3 y3))

def b2yVal (x1 y1 x2 y2 x3 y3 : ModP) : ModP :=
  ModP.add (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3))
    (ModP.mul (ModP.ofInt (-1))
      (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP x1)
        (nx23Val x2 y2 x3 y3)) y1) (ny23Val x2 y2 x3 y3)))

/-- Intermediate points S = P+Q and T = Q+R, value level. -/
def sxVal (x1 y1 x2 y2 inv12X : ModP) : ModP :=
  ModP.mul (nx12Val x1 y1 x2 y2) inv12X
def syVal (x1 y1 x2 y2 inv12Y : ModP) : ModP :=
  ModP.mul (ny12Val x1 y1 x2 y2) inv12Y
def txVal (x2 y2 x3 y3 inv23X : ModP) : ModP :=
  ModP.mul (nx23Val x2 y2 x3 y3) inv23X
def tyVal (x2 y2 x3 y3 inv23Y : ModP) : ModP :=
  ModP.mul (ny23Val x2 y2 x3 y3) inv23Y

/-- SR = (P+Q)+R and PT = P+(Q+R) numerators / denominators,
    value level (EdwardsClosure dxVal/dyVal/nxVal/nyVal applied
    to the intermediate points). -/
def nxSRVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y : ModP) : ModP :=
  EdwardsClosure.nxVal (sxVal x1 y1 x2 y2 inv12X) (syVal x1 y1 x2 y2 inv12Y) x3 y3
def nySRVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y : ModP) : ModP :=
  EdwardsClosure.nyVal (sxVal x1 y1 x2 y2 inv12X) (syVal x1 y1 x2 y2 inv12Y) x3 y3
def dxSRVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y : ModP) : ModP :=
  EdwardsClosure.dxVal (sxVal x1 y1 x2 y2 inv12X) (syVal x1 y1 x2 y2 inv12Y) x3 y3
def dySRVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y : ModP) : ModP :=
  EdwardsClosure.dyVal (sxVal x1 y1 x2 y2 inv12X) (syVal x1 y1 x2 y2 inv12Y) x3 y3
def nxPTVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y : ModP) : ModP :=
  EdwardsClosure.nxVal x1 y1 (txVal x2 y2 x3 y3 inv23X) (tyVal x2 y2 x3 y3 inv23Y)
def nyPTVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y : ModP) : ModP :=
  EdwardsClosure.nyVal x1 y1 (txVal x2 y2 x3 y3 inv23X) (tyVal x2 y2 x3 y3 inv23Y)
def dxPTVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y : ModP) : ModP :=
  EdwardsClosure.dxVal x1 y1 (txVal x2 y2 x3 y3 inv23X) (tyVal x2 y2 x3 y3 inv23Y)
def dyPTVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y : ModP) : ModP :=
  EdwardsClosure.dyVal x1 y1 (txVal x2 y2 x3 y3 inv23X) (tyVal x2 y2 x3 y3 inv23Y)

/-- SR and PT themselves, value level. -/
def srXVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX : ModP) : ModP :=
  ModP.mul (nxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRX
def srYVal (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY : ModP) : ModP :=
  ModP.mul (nySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRY
def ptXVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX : ModP) : ModP :=
  ModP.mul (nxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTX
def ptYVal (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY : ModP) : ModP :=
  ModP.mul (nyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTY

/-- Cancel an inverse on the right: (a * inv) * d = a when d * inv = 1. -/
theorem mul_inv_cancel {a inv d : ModP} (h : ModP.mul d inv = ModP.one) :
    ModP.mul (ModP.mul a inv) d = a := by
  calc ModP.mul (ModP.mul a inv) d
      = ModP.mul a (ModP.mul inv d) := ModP.mul_assoc _ _ _
    _ = ModP.mul a (ModP.mul d inv) := by rw [ModP.mul_comm inv d]
    _ = ModP.mul a ModP.one := by rw [h]
    _ = a := ModP.mul_one _

/-- Numerator-times-cleared-denominator, X shape:
    (P*v + u*Q) * (Dx*Dy) = (a*v)*Dy + (u*b)*Dx, when
    P*Dx = a and Q*Dy = b. -/
theorem add_mul_shape {P Q u v Dx Dy a b : ModP}
    (hP : ModP.mul P Dx = a) (hQ : ModP.mul Q Dy = b) :
    ModP.mul (ModP.add (ModP.mul P v) (ModP.mul u Q)) (ModP.mul Dx Dy) =
      ModP.add (ModP.mul (ModP.mul a v) Dy) (ModP.mul (ModP.mul u b) Dx) := by
  have ht1 : ModP.mul (ModP.mul P v) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul a v) Dy := by
    calc ModP.mul (ModP.mul P v) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul P Dx) (ModP.mul v Dy) :=
          PolyNorm.mul_mul_comm4 _ _ _ _
      _ = ModP.mul a (ModP.mul v Dy) := by rw [hP]
      _ = ModP.mul (ModP.mul a v) Dy := (ModP.mul_assoc _ _ _).symm
  have ht2 : ModP.mul (ModP.mul u Q) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul u b) Dx := by
    calc ModP.mul (ModP.mul u Q) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul u Dx) (ModP.mul Q Dy) :=
          PolyNorm.mul_mul_comm4 _ _ _ _
      _ = ModP.mul (ModP.mul u Dx) b := by rw [hQ]
      _ = ModP.mul u (ModP.mul Dx b) := ModP.mul_assoc _ _ _
      _ = ModP.mul u (ModP.mul b Dx) := by rw [ModP.mul_comm Dx b]
      _ = ModP.mul (ModP.mul u b) Dx := (ModP.mul_assoc _ _ _).symm
  calc ModP.mul (ModP.add (ModP.mul P v) (ModP.mul u Q)) (ModP.mul Dx Dy)
      = ModP.add (ModP.mul (ModP.mul P v) (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul u Q) (ModP.mul Dx Dy)) :=
        ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul (ModP.mul a v) Dy) (ModP.mul (ModP.mul u b) Dx) := by
        rw [ht1, ht2]

/-- Numerator-times-cleared-denominator, Y shape:
    (Q*v + u*P) * (Dx*Dy) = (b*v)*Dx + (a*u)*Dy, when
    P*Dx = a and Q*Dy = b. -/
theorem add_mul_shape_cross {P Q u v Dx Dy a b : ModP}
    (hP : ModP.mul P Dx = a) (hQ : ModP.mul Q Dy = b) :
    ModP.mul (ModP.add (ModP.mul Q v) (ModP.mul u P)) (ModP.mul Dx Dy) =
      ModP.add (ModP.mul (ModP.mul b v) Dx) (ModP.mul (ModP.mul a u) Dy) := by
  have ht1 : ModP.mul (ModP.mul Q v) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul b v) Dx := by
    calc ModP.mul (ModP.mul Q v) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul Q Dy) (ModP.mul v Dx) :=
          PolyNorm.mul_mul_cross _ _ _ _
      _ = ModP.mul b (ModP.mul v Dx) := by rw [hQ]
      _ = ModP.mul (ModP.mul b v) Dx := (ModP.mul_assoc _ _ _).symm
  have ht2 : ModP.mul (ModP.mul u P) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul a u) Dy := by
    calc ModP.mul (ModP.mul u P) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul u Dy) (ModP.mul P Dx) :=
          PolyNorm.mul_mul_cross _ _ _ _
      _ = ModP.mul (ModP.mul u Dy) a := by rw [hP]
      _ = ModP.mul u (ModP.mul Dy a) := ModP.mul_assoc _ _ _
      _ = ModP.mul u (ModP.mul a Dy) := by rw [ModP.mul_comm Dy a]
      _ = ModP.mul (ModP.mul u a) Dy := (ModP.mul_assoc _ _ _).symm
      _ = ModP.mul (ModP.mul a u) Dy := by rw [ModP.mul_comm u a]
  calc ModP.mul (ModP.add (ModP.mul Q v) (ModP.mul u P)) (ModP.mul Dx Dy)
      = ModP.add (ModP.mul (ModP.mul Q v) (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul u P) (ModP.mul Dx Dy)) :=
        ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul (ModP.mul b v) Dx) (ModP.mul (ModP.mul a u) Dy) := by
        rw [ht1, ht2]

/-- d-term, SR shape: (d * ((P*u)*(Q*v))) * (Dx*Dy)
    = ((((d*a)*u)*b)*v), when P*Dx = a and Q*Dy = b. -/
theorem dterm_shape_SR {P Q u v Dx Dy a b d : ModP}
    (hP : ModP.mul P Dx = a) (hQ : ModP.mul Q Dy = b) :
    ModP.mul (ModP.mul d (ModP.mul (ModP.mul P u) (ModP.mul Q v)))
        (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul (ModP.mul (ModP.mul d a) u) b) v := by
  have hPu : ModP.mul (ModP.mul P u) Dx = ModP.mul a u := by
    calc ModP.mul (ModP.mul P u) Dx
        = ModP.mul P (ModP.mul u Dx) := ModP.mul_assoc _ _ _
      _ = ModP.mul P (ModP.mul Dx u) := by rw [ModP.mul_comm u Dx]
      _ = ModP.mul (ModP.mul P Dx) u := (ModP.mul_assoc _ _ _).symm
      _ = ModP.mul a u := by rw [hP]
  have hQv : ModP.mul (ModP.mul Q v) Dy = ModP.mul b v := by
    calc ModP.mul (ModP.mul Q v) Dy
        = ModP.mul Q (ModP.mul v Dy) := ModP.mul_assoc _ _ _
      _ = ModP.mul Q (ModP.mul Dy v) := by rw [ModP.mul_comm v Dy]
      _ = ModP.mul (ModP.mul Q Dy) v := (ModP.mul_assoc _ _ _).symm
      _ = ModP.mul b v := by rw [hQ]
  have ht : ModP.mul (ModP.mul (ModP.mul P u) (ModP.mul Q v)) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul a u) (ModP.mul b v) := by
    calc ModP.mul (ModP.mul (ModP.mul P u) (ModP.mul Q v)) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul (ModP.mul P u) Dx) (ModP.mul (ModP.mul Q v) Dy) :=
          PolyNorm.mul_mul_comm4 _ _ _ _
      _ = ModP.mul (ModP.mul a u) (ModP.mul b v) := by rw [hPu, hQv]
  calc ModP.mul (ModP.mul d (ModP.mul (ModP.mul P u) (ModP.mul Q v)))
        (ModP.mul Dx Dy)
      = ModP.mul d (ModP.mul (ModP.mul (ModP.mul P u) (ModP.mul Q v))
          (ModP.mul Dx Dy)) := ModP.mul_assoc _ _ _
    _ = ModP.mul d (ModP.mul (ModP.mul a u) (ModP.mul b v)) := by rw [ht]
    _ = ModP.mul (ModP.mul d (ModP.mul a u)) (ModP.mul b v) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (ModP.mul (ModP.mul d a) u) (ModP.mul b v) := by
        rw [← ModP.mul_assoc d a u]
    _ = ModP.mul (ModP.mul (ModP.mul (ModP.mul d a) u) b) v :=
        (ModP.mul_assoc _ _ _).symm

/-- d-term, PT shape: (d * ((u*P)*(v*Q))) * (Dx*Dy)
    = ((((d*u)*a)*v)*b), when P*Dx = a and Q*Dy = b. -/
theorem dterm_shape_PT {P Q u v Dx Dy a b d : ModP}
    (hP : ModP.mul P Dx = a) (hQ : ModP.mul Q Dy = b) :
    ModP.mul (ModP.mul d (ModP.mul (ModP.mul u P) (ModP.mul v Q)))
        (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul (ModP.mul (ModP.mul d u) a) v) b := by
  have huP : ModP.mul (ModP.mul u P) Dx = ModP.mul u a := by
    calc ModP.mul (ModP.mul u P) Dx
        = ModP.mul u (ModP.mul P Dx) := ModP.mul_assoc _ _ _
      _ = ModP.mul u a := by rw [hP]
  have hvQ : ModP.mul (ModP.mul v Q) Dy = ModP.mul v b := by
    calc ModP.mul (ModP.mul v Q) Dy
        = ModP.mul v (ModP.mul Q Dy) := ModP.mul_assoc _ _ _
      _ = ModP.mul v b := by rw [hQ]
  have ht : ModP.mul (ModP.mul (ModP.mul u P) (ModP.mul v Q)) (ModP.mul Dx Dy) =
      ModP.mul (ModP.mul u a) (ModP.mul v b) := by
    calc ModP.mul (ModP.mul (ModP.mul u P) (ModP.mul v Q)) (ModP.mul Dx Dy)
        = ModP.mul (ModP.mul (ModP.mul u P) Dx) (ModP.mul (ModP.mul v Q) Dy) :=
          PolyNorm.mul_mul_comm4 _ _ _ _
      _ = ModP.mul (ModP.mul u a) (ModP.mul v b) := by rw [huP, hvQ]
  calc ModP.mul (ModP.mul d (ModP.mul (ModP.mul u P) (ModP.mul v Q)))
        (ModP.mul Dx Dy)
      = ModP.mul d (ModP.mul (ModP.mul (ModP.mul u P) (ModP.mul v Q))
          (ModP.mul Dx Dy)) := ModP.mul_assoc _ _ _
    _ = ModP.mul d (ModP.mul (ModP.mul u a) (ModP.mul v b)) := by rw [ht]
    _ = ModP.mul (ModP.mul d (ModP.mul u a)) (ModP.mul v b) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (ModP.mul (ModP.mul d u) a) (ModP.mul v b) := by
        rw [← ModP.mul_assoc d u a]
    _ = ModP.mul (ModP.mul (ModP.mul (ModP.mul d u) a) v) b :=
        (ModP.mul_assoc _ _ _).symm

/-- A cleared denominator is invertible, from the inverses of its
    factors: (DxS * (Dx*Dy)) * (invS * (invX*invY)) = 1. -/
theorem mul_cleared_inv {DxS Dx Dy invS invX invY : ModP}
    (hS : ModP.mul DxS invS = ModP.one)
    (hX : ModP.mul Dx invX = ModP.one)
    (hY : ModP.mul Dy invY = ModP.one) :
    ModP.mul (ModP.mul DxS (ModP.mul Dx Dy))
      (ModP.mul invS (ModP.mul invX invY)) = ModP.one := by
  calc ModP.mul (ModP.mul DxS (ModP.mul Dx Dy))
        (ModP.mul invS (ModP.mul invX invY))
      = ModP.mul (ModP.mul DxS invS)
          (ModP.mul (ModP.mul Dx Dy) (ModP.mul invX invY)) :=
        PolyNorm.mul_mul_comm4 _ _ _ _
    _ = ModP.mul (ModP.mul DxS invS)
          (ModP.mul (ModP.mul Dx invX) (ModP.mul Dy invY)) := by
        rw [PolyNorm.mul_mul_comm4 Dx Dy invX invY]
    _ = ModP.mul ModP.one (ModP.mul ModP.one ModP.one) := by
        rw [hS, hX, hY]
    _ = ModP.one := by simp only [ModP.mul_one]

/-- From SR*B1 = A1, PT*B2 = A2, A1*B2 = A2*B1 and B1, B2
    invertible, conclude SR = PT. -/
theorem eq_of_times {SR PT A1 B1 A2 B2 invB1 invB2 : ModP}
    (hSR : ModP.mul SR B1 = A1) (hPT : ModP.mul PT B2 = A2)
    (hCross : ModP.mul A1 B2 = ModP.mul A2 B1)
    (hB1 : ModP.mul B1 invB1 = ModP.one) (hB2 : ModP.mul B2 invB2 = ModP.one) :
    SR = PT := by
  have hSR' : SR = ModP.mul A1 invB1 := by
    calc SR = ModP.mul SR ModP.one := (ModP.mul_one _).symm
      _ = ModP.mul SR (ModP.mul B1 invB1) := by rw [hB1]
      _ = ModP.mul (ModP.mul SR B1) invB1 := (ModP.mul_assoc _ _ _).symm
      _ = ModP.mul A1 invB1 := by rw [hSR]
  have hPT' : PT = ModP.mul A2 invB2 := by
    calc PT = ModP.mul PT ModP.one := (ModP.mul_one _).symm
      _ = ModP.mul PT (ModP.mul B2 invB2) := by rw [hB2]
      _ = ModP.mul (ModP.mul PT B2) invB2 := (ModP.mul_assoc _ _ _).symm
      _ = ModP.mul A2 invB2 := by rw [hPT]
  have hA : ModP.mul A1 invB1 = ModP.mul A2 invB2 := by
    have h1 : ModP.mul (ModP.mul A1 B2) (ModP.mul invB1 invB2) =
        ModP.mul A1 invB1 := by
      calc ModP.mul (ModP.mul A1 B2) (ModP.mul invB1 invB2)
          = ModP.mul (ModP.mul A1 invB1) (ModP.mul B2 invB2) :=
            PolyNorm.mul_mul_comm4 _ _ _ _
        _ = ModP.mul (ModP.mul A1 invB1) ModP.one := by rw [hB2]
        _ = ModP.mul A1 invB1 := ModP.mul_one _
    have h2 : ModP.mul (ModP.mul A2 B1) (ModP.mul invB1 invB2) =
        ModP.mul A2 invB2 := by
      calc ModP.mul (ModP.mul A2 B1) (ModP.mul invB1 invB2)
          = ModP.mul (ModP.mul A2 invB2) (ModP.mul B1 invB1) :=
            PolyNorm.mul_mul_cross _ _ _ _
        _ = ModP.mul (ModP.mul A2 invB2) ModP.one := by rw [hB1]
        _ = ModP.mul A2 invB2 := ModP.mul_one _
    calc ModP.mul A1 invB1
        = ModP.mul (ModP.mul A1 B2) (ModP.mul invB1 invB2) := h1.symm
      _ = ModP.mul (ModP.mul A2 B1) (ModP.mul invB1 invB2) := by rw [hCross]
      _ = ModP.mul A2 invB2 := h2
  rw [hSR', hPT', hA]

/-- Evaluation lemmas: the 7-variable Expr trees evaluate to the
    value definitions, by rfl (associations match by construction). -/
theorem eval_nx12 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) nx12Expr = nx12Val x1 y1 x2 y2 := rfl

theorem eval_ny12 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) ny12Expr = ny12Val x1 y1 x2 y2 := rfl

theorem eval_dx12 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) dx12Expr = dx12Val x1 y1 x2 y2 := rfl

theorem eval_dy12 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) dy12Expr = dy12Val x1 y1 x2 y2 := rfl

theorem eval_nx23 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) nx23Expr = nx23Val x2 y2 x3 y3 := rfl

theorem eval_ny23 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) ny23Expr = ny23Val x2 y2 x3 y3 := rfl

theorem eval_dx23 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) dx23Expr = dx23Val x2 y2 x3 y3 := rfl

theorem eval_dy23 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) dy23Expr = dy23Val x2 y2 x3 y3 := rfl

theorem eval_a1x (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) a1xExpr = a1xVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_b1x (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) b1xExpr = b1xVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_a1y (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) a1yExpr = a1yVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_b1y (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) b1yExpr = b1yVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_a2x (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) a2xExpr = a2xVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_b2x (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) b2xExpr = b2xVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_a2y (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) a2yExpr = a2yVal x1 y1 x2 y2 x3 y3 := rfl

theorem eval_b2y (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) b2yExpr = b2yVal x1 y1 x2 y2 x3 y3 := rfl

/-- The 7-variable sum-form curve equations evaluate to the same
    ModP values as the 5-variable sum form for the single point. -/
theorem eval_sum1_7 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum1Expr7 =
      PolyNorm.evalExpr (EdwardsClosure.pointVars x1 y1) EdwardsClosure.sumExpr := rfl

theorem eval_sum2_7 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum2Expr7 =
      PolyNorm.evalExpr (EdwardsClosure.pointVars x2 y2) EdwardsClosure.sumExpr := rfl

theorem eval_sum3_7 (x1 y1 x2 y2 x3 y3 : ModP) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum3Expr7 =
      PolyNorm.evalExpr (EdwardsClosure.pointVars x3 y3) EdwardsClosure.sumExpr := rfl

/-- Each point's 7-variable curve equation evaluates to zero. -/
theorem eval_e1_7 (x1 y1 x2 y2 x3 y3 : ModP) (hP : EdwardsClosure.onCurveModP x1 y1) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) e1Expr7 = ModP.zero := by
  calc evalExpr (assocVars x1 y1 x2 y2 x3 y3) e1Expr7
      = evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum1Expr7 :=
        (eval_eq_of_norm_eq _ _ _ norm_sum_e1_7).symm
    _ = PolyNorm.evalExpr (EdwardsClosure.pointVars x1 y1) EdwardsClosure.sumExpr :=
        eval_sum1_7 x1 y1 x2 y2 x3 y3
    _ = ModP.zero := hP

theorem eval_e2_7 (x1 y1 x2 y2 x3 y3 : ModP) (hQ : EdwardsClosure.onCurveModP x2 y2) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) e2Expr7 = ModP.zero := by
  calc evalExpr (assocVars x1 y1 x2 y2 x3 y3) e2Expr7
      = evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum2Expr7 :=
        (eval_eq_of_norm_eq _ _ _ norm_sum_e2_7).symm
    _ = PolyNorm.evalExpr (EdwardsClosure.pointVars x2 y2) EdwardsClosure.sumExpr :=
        eval_sum2_7 x1 y1 x2 y2 x3 y3
    _ = ModP.zero := hQ

theorem eval_e3_7 (x1 y1 x2 y2 x3 y3 : ModP) (hR : EdwardsClosure.onCurveModP x3 y3) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) e3Expr7 = ModP.zero := by
  calc evalExpr (assocVars x1 y1 x2 y2 x3 y3) e3Expr7
      = evalExpr (assocVars x1 y1 x2 y2 x3 y3) sum3Expr7 :=
        (eval_eq_of_norm_eq _ _ _ norm_sum_e3_7).symm
    _ = PolyNorm.evalExpr (EdwardsClosure.pointVars x3 y3) EdwardsClosure.sumExpr :=
        eval_sum3_7 x1 y1 x2 y2 x3 y3
    _ = ModP.zero := hR

/-- The cleared polynomials evaluate to zero for on-curve points. -/
theorem eval_fx_zero (x1 y1 x2 y2 x3 y3 : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hR : EdwardsClosure.onCurveModP x3 y3) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) fxExpr = ModP.zero := by
  have hF : evalExpr (assocVars x1 y1 x2 y2 x3 y3) fxExpr =
      evalExpr (assocVars x1 y1 x2 y2 x3 y3)
        (Expr.add (Expr.mul certX1Expr e1Expr7)
          (Expr.add (Expr.mul certX2Expr e2Expr7)
            (Expr.mul certX3Expr e3Expr7))) :=
    eval_eq_of_norm_eq _ _ _ norm_Fx_cert
  have he1 := eval_e1_7 x1 y1 x2 y2 x3 y3 hP
  have he2 := eval_e2_7 x1 y1 x2 y2 x3 y3 hQ
  have he3 := eval_e3_7 x1 y1 x2 y2 x3 y3 hR
  rw [hF]
  simp [evalExpr, he1, he2, he3, ModP.mul_zero_val, ModP.add_zero]

theorem eval_fy_zero (x1 y1 x2 y2 x3 y3 : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hR : EdwardsClosure.onCurveModP x3 y3) :
    evalExpr (assocVars x1 y1 x2 y2 x3 y3) fyExpr = ModP.zero := by
  have hF : evalExpr (assocVars x1 y1 x2 y2 x3 y3) fyExpr =
      evalExpr (assocVars x1 y1 x2 y2 x3 y3)
        (Expr.add (Expr.mul certY1Expr e1Expr7)
          (Expr.add (Expr.mul certY2Expr e2Expr7)
            (Expr.mul certY3Expr e3Expr7))) :=
    eval_eq_of_norm_eq _ _ _ norm_Fy_cert
  have he1 := eval_e1_7 x1 y1 x2 y2 x3 y3 hP
  have he2 := eval_e2_7 x1 y1 x2 y2 x3 y3 hQ
  have he3 := eval_e3_7 x1 y1 x2 y2 x3 y3 hR
  rw [hF]
  simp [evalExpr, he1, he2, he3, ModP.mul_zero_val, ModP.add_zero]

/-- Multiplication by the constant -1 is negation in ModP. -/
theorem mul_neg_one_left {a : ModP} :
    ModP.mul (ModP.ofInt (-1)) a = ModP.neg a := by
  apply Subtype.ext
  show ((ModP.ofInt (-1)).val * a.val) % ModPField.primeP = (-a.val) % ModPField.primeP
  have h1 : (-1 : Int) % ModPField.primeP = ModPField.primeP - 1 := by
    show (-1 : Int) % (2 ^ 255 - 19) = (2 ^ 255 - 19) - 1
    decide
  rw [ModP.ofInt_val, h1]
  have h2 : (ModPField.primeP - 1) * a.val =
      ModPField.primeP * a.val - a.val := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h2]
  calc (ModPField.primeP * a.val - a.val) % ModPField.primeP
      = ((ModPField.primeP * a.val) % ModPField.primeP -
          a.val % ModPField.primeP) % ModPField.primeP := Int.sub_emod _ _ _
    _ = (0 - a.val % ModPField.primeP) % ModPField.primeP := by
        have hz : (ModPField.primeP * a.val) % ModPField.primeP = 0 := by
          rw [Int.mul_emod, Int.emod_self]
          simp
        rw [hz]
    _ = (-a.val) % ModPField.primeP := by
        have ha : a.val % ModPField.primeP = a.val := ModP.val_emod_self a
        rw [ha]
        simp only [Int.zero_sub]

/-- From x + (-y) = 0, conclude x = y. -/
theorem eq_of_add_neg_eq_zero {x y : ModP}
    (h : ModP.add x (ModP.neg y) = ModP.zero) : x = y := by
  calc x = ModP.add x ModP.zero := (ModP.add_zero _).symm
    _ = ModP.add x (ModP.add (ModP.neg y) y) := by rw [ModP.neg_add]
    _ = ModP.add (ModP.add x (ModP.neg y)) y := (ModP.add_assoc _ _ _).symm
    _ = ModP.add ModP.zero y := by rw [h]
    _ = y := ModP.zero_add _

/-- Cross equalities: A1x*B2x = A2x*B1x and A1y*B2y = A2y*B1y. -/
theorem cross_x (x1 y1 x2 y2 x3 y3 : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hR : EdwardsClosure.onCurveModP x3 y3) :
    ModP.mul (a1xVal x1 y1 x2 y2 x3 y3) (b2xVal x1 y1 x2 y2 x3 y3) =
      ModP.mul (a2xVal x1 y1 x2 y2 x3 y3) (b1xVal x1 y1 x2 y2 x3 y3) := by
  have h0 := eval_fx_zero x1 y1 x2 y2 x3 y3 hP hQ hR
  have hfx : evalExpr (assocVars x1 y1 x2 y2 x3 y3) fxExpr =
      ModP.add (ModP.mul (a1xVal x1 y1 x2 y2 x3 y3) (b2xVal x1 y1 x2 y2 x3 y3))
        (ModP.mul (ModP.ofInt (-1))
          (ModP.mul (a2xVal x1 y1 x2 y2 x3 y3) (b1xVal x1 y1 x2 y2 x3 y3))) := rfl
  rw [hfx, mul_neg_one_left] at h0
  exact eq_of_add_neg_eq_zero h0

theorem cross_y (x1 y1 x2 y2 x3 y3 : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hR : EdwardsClosure.onCurveModP x3 y3) :
    ModP.mul (a1yVal x1 y1 x2 y2 x3 y3) (b2yVal x1 y1 x2 y2 x3 y3) =
      ModP.mul (a2yVal x1 y1 x2 y2 x3 y3) (b1yVal x1 y1 x2 y2 x3 y3) := by
  have h0 := eval_fy_zero x1 y1 x2 y2 x3 y3 hP hQ hR
  have hfy : evalExpr (assocVars x1 y1 x2 y2 x3 y3) fyExpr =
      ModP.add (ModP.mul (a1yVal x1 y1 x2 y2 x3 y3) (b2yVal x1 y1 x2 y2 x3 y3))
        (ModP.mul (ModP.ofInt (-1))
          (ModP.mul (a2yVal x1 y1 x2 y2 x3 y3) (b1yVal x1 y1 x2 y2 x3 y3))) := rfl
  rw [hfy, mul_neg_one_left] at h0
  exact eq_of_add_neg_eq_zero h0

/-- Cleared denominators, generic SR shape: the denominator of
    (P,Q)+(u,v), times (Dx*Dy), is the cleared denominator. -/
theorem dx_cleared_SR {a b invX invY u v Dx Dy : ModP}
    (hX : ModP.mul Dx invX = ModP.one) (hY : ModP.mul Dy invY = ModP.one) :
    ModP.mul (EdwardsClosure.dxVal (ModP.mul a invX) (ModP.mul b invY) u v)
        (ModP.mul Dx Dy) =
      ModP.add (ModP.mul Dx Dy)
        (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP a) u) b) v) := by
  have hP : ModP.mul (ModP.mul a invX) Dx = a := mul_inv_cancel hX
  have hQ : ModP.mul (ModP.mul b invY) Dy = b := mul_inv_cancel hY
  show ModP.mul (ModP.add ModP.one (ModP.mul EdwardsClosure.dModP
        (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v))))
      (ModP.mul Dx Dy) = _
  calc ModP.mul (ModP.add ModP.one (ModP.mul EdwardsClosure.dModP
          (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v))))
        (ModP.mul Dx Dy)
      = ModP.add (ModP.mul ModP.one (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v)))
            (ModP.mul Dx Dy)) := ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v)))
            (ModP.mul Dx Dy)) := by rw [ModP.one_mul]
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP a) u) b) v) := by
        rw [dterm_shape_SR hP hQ]

theorem dy_cleared_SR {a b invX invY u v Dx Dy : ModP}
    (hX : ModP.mul Dx invX = ModP.one) (hY : ModP.mul Dy invY = ModP.one) :
    ModP.mul (EdwardsClosure.dyVal (ModP.mul a invX) (ModP.mul b invY) u v)
        (ModP.mul Dx Dy) =
      ModP.add (ModP.mul Dx Dy)
        (ModP.mul (ModP.ofInt (-1))
          (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP a) u) b) v)) := by
  have hP : ModP.mul (ModP.mul a invX) Dx = a := mul_inv_cancel hX
  have hQ : ModP.mul (ModP.mul b invY) Dy = b := mul_inv_cancel hY
  show ModP.mul (ModP.add ModP.one (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
        (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v)))))
      (ModP.mul Dx Dy) = _
  calc ModP.mul (ModP.add ModP.one (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
          (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v)))))
        (ModP.mul Dx Dy)
      = ModP.add (ModP.mul ModP.one (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v))))
            (ModP.mul Dx Dy)) := ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul (ModP.mul a invX) u) (ModP.mul (ModP.mul b invY) v))))
            (ModP.mul Dx Dy)) := by rw [ModP.one_mul]
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP a) u) b) v)) := by
        rw [ModP.mul_assoc, dterm_shape_SR hP hQ]

/-- Cleared denominators, generic PT shape: the denominator of
    (u,v)+(P,Q), times (Dx*Dy), is the cleared denominator. -/
theorem dx_cleared_PT {a b invX invY u v Dx Dy : ModP}
    (hX : ModP.mul Dx invX = ModP.one) (hY : ModP.mul Dy invY = ModP.one) :
    ModP.mul (EdwardsClosure.dxVal u v (ModP.mul a invX) (ModP.mul b invY))
        (ModP.mul Dx Dy) =
      ModP.add (ModP.mul Dx Dy)
        (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP u) a) v) b) := by
  have hP : ModP.mul (ModP.mul a invX) Dx = a := mul_inv_cancel hX
  have hQ : ModP.mul (ModP.mul b invY) Dy = b := mul_inv_cancel hY
  show ModP.mul (ModP.add ModP.one (ModP.mul EdwardsClosure.dModP
        (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY)))))
      (ModP.mul Dx Dy) = _
  calc ModP.mul (ModP.add ModP.one (ModP.mul EdwardsClosure.dModP
          (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY)))))
        (ModP.mul Dx Dy)
      = ModP.add (ModP.mul ModP.one (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY))))
            (ModP.mul Dx Dy)) := ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY))))
            (ModP.mul Dx Dy)) := by rw [ModP.one_mul]
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP u) a) v) b) := by
        rw [dterm_shape_PT hP hQ]

theorem dy_cleared_PT {a b invX invY u v Dx Dy : ModP}
    (hX : ModP.mul Dx invX = ModP.one) (hY : ModP.mul Dy invY = ModP.one) :
    ModP.mul (EdwardsClosure.dyVal u v (ModP.mul a invX) (ModP.mul b invY))
        (ModP.mul Dx Dy) =
      ModP.add (ModP.mul Dx Dy)
        (ModP.mul (ModP.ofInt (-1))
          (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP u) a) v) b)) := by
  have hP : ModP.mul (ModP.mul a invX) Dx = a := mul_inv_cancel hX
  have hQ : ModP.mul (ModP.mul b invY) Dy = b := mul_inv_cancel hY
  show ModP.mul (ModP.add ModP.one (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
        (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY))))))
      (ModP.mul Dx Dy) = _
  calc ModP.mul (ModP.add ModP.one (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
          (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY))))))
        (ModP.mul Dx Dy)
      = ModP.add (ModP.mul ModP.one (ModP.mul Dx Dy))
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY)))))
            (ModP.mul Dx Dy)) := ModP.right_distrib _ _ _
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.mul (ModP.ofInt (-1)) (ModP.mul EdwardsClosure.dModP
            (ModP.mul (ModP.mul u (ModP.mul a invX)) (ModP.mul v (ModP.mul b invY)))))
            (ModP.mul Dx Dy)) := by rw [ModP.one_mul]
    _ = ModP.add (ModP.mul Dx Dy)
          (ModP.mul (ModP.ofInt (-1))
            (ModP.mul (ModP.mul (ModP.mul (ModP.mul EdwardsClosure.dModP u) a) v) b)) := by
        rw [ModP.mul_assoc, dterm_shape_PT hP hQ]

/-- SR times its cleared X denominator is the cleared numerator. -/
theorem srX_times (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX : ModP)
    (hX : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hY : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one)
    (hSRX : ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRX = ModP.one) :
    ModP.mul (srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX)
      (b1xVal x1 y1 x2 y2 x3 y3) = a1xVal x1 y1 x2 y2 x3 y3 := by
  have hb : b1xVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
        (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
    (dx_cleared_SR hX hY).symm
  have hcancel : ModP.mul (srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX)
      (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) =
      nxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y := mul_inv_cancel hSRX
  have hP : ModP.mul (sxVal x1 y1 x2 y2 inv12X) (dx12Val x1 y1 x2 y2) =
      nx12Val x1 y1 x2 y2 := mul_inv_cancel hX
  have hQ : ModP.mul (syVal x1 y1 x2 y2 inv12Y) (dy12Val x1 y1 x2 y2) =
      ny12Val x1 y1 x2 y2 := mul_inv_cancel hY
  calc ModP.mul (srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX)
        (b1xVal x1 y1 x2 y2 x3 y3)
      = ModP.mul (srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX)
          (ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
            (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2))) := by rw [hb]
    _ = ModP.mul (ModP.mul (srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX)
          (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y))
          (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (nxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
          (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) := by rw [hcancel]
    _ = a1xVal x1 y1 x2 y2 x3 y3 := add_mul_shape hP hQ

/-- SR times its cleared Y denominator is the cleared numerator. -/
theorem srY_times (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY : ModP)
    (hX : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hY : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one)
    (hSRY : ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRY = ModP.one) :
    ModP.mul (srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY)
      (b1yVal x1 y1 x2 y2 x3 y3) = a1yVal x1 y1 x2 y2 x3 y3 := by
  have hb : b1yVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
        (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
    (dy_cleared_SR hX hY).symm
  have hcancel : ModP.mul (srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY)
      (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) =
      nySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y := mul_inv_cancel hSRY
  have hP : ModP.mul (sxVal x1 y1 x2 y2 inv12X) (dx12Val x1 y1 x2 y2) =
      nx12Val x1 y1 x2 y2 := mul_inv_cancel hX
  have hQ : ModP.mul (syVal x1 y1 x2 y2 inv12Y) (dy12Val x1 y1 x2 y2) =
      ny12Val x1 y1 x2 y2 := mul_inv_cancel hY
  -- nyVal gives (sxVal * x3) as the second term; the Y-shape lemma
  -- needs (x3 * sxVal), so swap that factor first.
  have hswapY : nySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y =
      ModP.add (ModP.mul (syVal x1 y1 x2 y2 inv12Y) y3)
        (ModP.mul x3 (sxVal x1 y1 x2 y2 inv12X)) := by
    show ModP.add (ModP.mul (syVal x1 y1 x2 y2 inv12Y) y3)
        (ModP.mul (sxVal x1 y1 x2 y2 inv12X) x3) = _
    rw [ModP.mul_comm (sxVal x1 y1 x2 y2 inv12X) x3]
  calc ModP.mul (srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY)
        (b1yVal x1 y1 x2 y2 x3 y3)
      = ModP.mul (srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY)
          (ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
            (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2))) := by rw [hb]
    _ = ModP.mul (ModP.mul (srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY)
          (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y))
          (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (nySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
          (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) := by rw [hcancel]
    _ = ModP.mul (ModP.add (ModP.mul (syVal x1 y1 x2 y2 inv12Y) y3)
          (ModP.mul x3 (sxVal x1 y1 x2 y2 inv12X)))
          (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) := by rw [hswapY]
    _ = a1yVal x1 y1 x2 y2 x3 y3 := add_mul_shape_cross hP hQ

/-- PT times its cleared X denominator is the cleared numerator. -/
theorem ptX_times (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX : ModP)
    (hX : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hY : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one)
    (hPTX : ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTX = ModP.one) :
    ModP.mul (ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX)
      (b2xVal x1 y1 x2 y2 x3 y3) = a2xVal x1 y1 x2 y2 x3 y3 := by
  have hb : b2xVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
        (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
    (dx_cleared_PT hX hY).symm
  have hcancel : ModP.mul (ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX)
      (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) =
      nxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y := mul_inv_cancel hPTX
  have hP : ModP.mul (txVal x2 y2 x3 y3 inv23X) (dx23Val x2 y2 x3 y3) =
      nx23Val x2 y2 x3 y3 := mul_inv_cancel hX
  have hQ : ModP.mul (tyVal x2 y2 x3 y3 inv23Y) (dy23Val x2 y2 x3 y3) =
      ny23Val x2 y2 x3 y3 := mul_inv_cancel hY
  have hswap : nxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y =
      ModP.add (ModP.mul (txVal x2 y2 x3 y3 inv23X) y1)
        (ModP.mul x1 (tyVal x2 y2 x3 y3 inv23Y)) := ModP.add_comm _ _
  calc ModP.mul (ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX)
        (b2xVal x1 y1 x2 y2 x3 y3)
      = ModP.mul (ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX)
          (ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
            (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3))) := by rw [hb]
    _ = ModP.mul (ModP.mul (ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX)
          (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y))
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (nxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) := by rw [hcancel]
    _ = ModP.mul (ModP.add (ModP.mul (txVal x2 y2 x3 y3 inv23X) y1)
          (ModP.mul x1 (tyVal x2 y2 x3 y3 inv23Y)))
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) := by rw [hswap]
    _ = ModP.add (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) y1) (dy23Val x2 y2 x3 y3))
          (ModP.mul (ModP.mul x1 (ny23Val x2 y2 x3 y3)) (dx23Val x2 y2 x3 y3)) :=
        add_mul_shape hP hQ
    _ = a2xVal x1 y1 x2 y2 x3 y3 := ModP.add_comm _ _

/-- PT times its cleared Y denominator is the cleared numerator. -/
theorem ptY_times (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY : ModP)
    (hX : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hY : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one)
    (hPTY : ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTY = ModP.one) :
    ModP.mul (ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY)
      (b2yVal x1 y1 x2 y2 x3 y3) = a2yVal x1 y1 x2 y2 x3 y3 := by
  have hb : b2yVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
        (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
    (dy_cleared_PT hX hY).symm
  have hcancel : ModP.mul (ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY)
      (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) =
      nyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y := mul_inv_cancel hPTY
  have hP : ModP.mul (txVal x2 y2 x3 y3 inv23X) (dx23Val x2 y2 x3 y3) =
      nx23Val x2 y2 x3 y3 := mul_inv_cancel hX
  have hQ : ModP.mul (tyVal x2 y2 x3 y3 inv23Y) (dy23Val x2 y2 x3 y3) =
      ny23Val x2 y2 x3 y3 := mul_inv_cancel hY
  have hswap : nyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y =
      ModP.add (ModP.mul (tyVal x2 y2 x3 y3 inv23Y) y1)
        (ModP.mul x1 (txVal x2 y2 x3 y3 inv23X)) := by
    show ModP.add (ModP.mul y1 (tyVal x2 y2 x3 y3 inv23Y))
        (ModP.mul x1 (txVal x2 y2 x3 y3 inv23X)) = _
    rw [ModP.mul_comm y1 (tyVal x2 y2 x3 y3 inv23Y)]
  calc ModP.mul (ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY)
        (b2yVal x1 y1 x2 y2 x3 y3)
      = ModP.mul (ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY)
          (ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
            (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3))) := by rw [hb]
    _ = ModP.mul (ModP.mul (ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY)
          (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y))
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
        (ModP.mul_assoc _ _ _).symm
    _ = ModP.mul (nyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) := by rw [hcancel]
    _ = ModP.mul (ModP.add (ModP.mul (tyVal x2 y2 x3 y3 inv23Y) y1)
          (ModP.mul x1 (txVal x2 y2 x3 y3 inv23X)))
          (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) := by rw [hswap]
    _ = ModP.add (ModP.mul (ModP.mul (ny23Val x2 y2 x3 y3) y1) (dx23Val x2 y2 x3 y3))
          (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) x1) (dy23Val x2 y2 x3 y3)) :=
        add_mul_shape_cross hP hQ
    _ = a2yVal x1 y1 x2 y2 x3 y3 := by
        show ModP.add (ModP.mul (ModP.mul (ny23Val x2 y2 x3 y3) y1) (dx23Val x2 y2 x3 y3))
            (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) x1) (dy23Val x2 y2 x3 y3)) =
          ModP.add (ModP.mul (ModP.mul y1 (ny23Val x2 y2 x3 y3)) (dx23Val x2 y2 x3 y3))
            (ModP.mul (ModP.mul (nx23Val x2 y2 x3 y3) x1) (dy23Val x2 y2 x3 y3))
        rw [ModP.mul_comm (ny23Val x2 y2 x3 y3) y1]

/-- The cleared denominators are invertible, from the supplied inverses. -/
theorem invB1x (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX : ModP)
    (hX : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hY : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one)
    (hSRX : ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRX = ModP.one) :
    ModP.mul (b1xVal x1 y1 x2 y2 x3 y3)
      (ModP.mul invSRX (ModP.mul inv12X inv12Y)) = ModP.one := by
  have hb : b1xVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
        (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
    (dx_cleared_SR hX hY).symm
  rw [hb]
  exact mul_cleared_inv hSRX hX hY

theorem invB1y (x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY : ModP)
    (hX : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hY : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one)
    (hSRY : ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRY = ModP.one) :
    ModP.mul (b1yVal x1 y1 x2 y2 x3 y3)
      (ModP.mul invSRY (ModP.mul inv12X inv12Y)) = ModP.one := by
  have hb : b1yVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y)
        (ModP.mul (dx12Val x1 y1 x2 y2) (dy12Val x1 y1 x2 y2)) :=
    (dy_cleared_SR hX hY).symm
  rw [hb]
  exact mul_cleared_inv hSRY hX hY

theorem invB2x (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX : ModP)
    (hX : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hY : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one)
    (hPTX : ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTX = ModP.one) :
    ModP.mul (b2xVal x1 y1 x2 y2 x3 y3)
      (ModP.mul invPTX (ModP.mul inv23X inv23Y)) = ModP.one := by
  have hb : b2xVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
        (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
    (dx_cleared_PT hX hY).symm
  rw [hb]
  exact mul_cleared_inv hPTX hX hY

theorem invB2y (x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY : ModP)
    (hX : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hY : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one)
    (hPTY : ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTY = ModP.one) :
    ModP.mul (b2yVal x1 y1 x2 y2 x3 y3)
      (ModP.mul invPTY (ModP.mul inv23X inv23Y)) = ModP.one := by
  have hb : b2yVal x1 y1 x2 y2 x3 y3 =
      ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y)
        (ModP.mul (dx23Val x2 y2 x3 y3) (dy23Val x2 y2 x3 y3)) :=
    (dy_cleared_PT hX hY).symm
  rw [hb]
  exact mul_cleared_inv hPTY hX hY

/-- The intermediate points S = P+Q and T = Q+R are on the curve,
    by edwards_add_closure. -/
theorem s_onCurve (x1 y1 x2 y2 inv12X inv12Y : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hX : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hY : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one) :
    EdwardsClosure.onCurveModP (sxVal x1 y1 x2 y2 inv12X) (syVal x1 y1 x2 y2 inv12Y) :=
  EdwardsClosure.edwards_add_closure x1 y1 x2 y2 inv12X inv12Y hP hQ hX hY

theorem t_onCurve (x2 y2 x3 y3 inv23X inv23Y : ModP)
    (hQ : EdwardsClosure.onCurveModP x2 y2) (hR : EdwardsClosure.onCurveModP x3 y3)
    (hX : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hY : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one) :
    EdwardsClosure.onCurveModP (txVal x2 y2 x3 y3 inv23X) (tyVal x2 y2 x3 y3 inv23Y) :=
  EdwardsClosure.edwards_add_closure x2 y2 x3 y3 inv23X inv23Y hQ hR hX hY

/-- Edwards addition associativity in ModP: for on-curve points
    P, Q, R, with supplied ModP inverses of all eight addition
    denominators (P+Q, Q+R, (P+Q)+R, P+(Q+R)), the two bracketings
    agree in both coordinates. Denominators being invertible is a
    hypothesis, as in edwards_add_closure: general inverse
    existence is Phase 3, not claimed here. -/
theorem edwards_add_assoc
    (x1 y1 x2 y2 x3 y3 inv12X inv12Y inv23X inv23Y invSRX invSRY invPTX invPTY : ModP)
    (hP : EdwardsClosure.onCurveModP x1 y1) (hQ : EdwardsClosure.onCurveModP x2 y2)
    (hR : EdwardsClosure.onCurveModP x3 y3)
    (hInv12X : ModP.mul (dx12Val x1 y1 x2 y2) inv12X = ModP.one)
    (hInv12Y : ModP.mul (dy12Val x1 y1 x2 y2) inv12Y = ModP.one)
    (hInv23X : ModP.mul (dx23Val x2 y2 x3 y3) inv23X = ModP.one)
    (hInv23Y : ModP.mul (dy23Val x2 y2 x3 y3) inv23Y = ModP.one)
    (hInvSRX : ModP.mul (dxSRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRX = ModP.one)
    (hInvSRY : ModP.mul (dySRVal x1 y1 x2 y2 x3 y3 inv12X inv12Y) invSRY = ModP.one)
    (hInvPTX : ModP.mul (dxPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTX = ModP.one)
    (hInvPTY : ModP.mul (dyPTVal x1 y1 x2 y2 x3 y3 inv23X inv23Y) invPTY = ModP.one) :
    srXVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX =
        ptXVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX ∧
      srYVal x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY =
        ptYVal x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY := by
  have hSX := srX_times x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX hInv12X hInv12Y hInvSRX
  have hSY := srY_times x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY hInv12X hInv12Y hInvSRY
  have hPX := ptX_times x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX hInv23X hInv23Y hInvPTX
  have hPY := ptY_times x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY hInv23X hInv23Y hInvPTY
  have hCX := cross_x x1 y1 x2 y2 x3 y3 hP hQ hR
  have hCY := cross_y x1 y1 x2 y2 x3 y3 hP hQ hR
  have hB1X := invB1x x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRX hInv12X hInv12Y hInvSRX
  have hB1Y := invB1y x1 y1 x2 y2 x3 y3 inv12X inv12Y invSRY hInv12X hInv12Y hInvSRY
  have hB2X := invB2x x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTX hInv23X hInv23Y hInvPTX
  have hB2Y := invB2y x1 y1 x2 y2 x3 y3 inv23X inv23Y invPTY hInv23X hInv23Y hInvPTY
  exact ⟨eq_of_times hSX hPX hCX hB1X hB2X, eq_of_times hSY hPY hCY hB1Y hB2Y⟩

end EdwardsAssocProof
