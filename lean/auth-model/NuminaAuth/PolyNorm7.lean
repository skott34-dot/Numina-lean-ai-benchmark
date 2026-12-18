/-
  Polynomial normaliser for ModP ring expressions, 7-variable copy — Phase 1, associativity,
  duplicated from PolyNorm.lean (5 variables) with a 7-tuple exponent, Oct 24, 2026.
  custom from-scratch, core-only Lean 4.35.0, Oct 24, 2026.
  NO Mathlib, NO `ring` tactic.

  Purpose: discharge polynomial identities over the ModP ring
  (NuminaAuth/ModPField.lean) by reflection. A polynomial is a
  list of monomials (coefficient in ModP, exponent tuple in
  seven variables x1, y1, x2, y2, x3, y3, d, where d is treated as a
  variable whose value is the curve constant). Normalisation
  sorts monomials by exponent (insertion, merging like terms,
  dropping zero coefficients) and expands products. The key
  theorem is `norm_correct`: evaluating the normal form of an
  expression gives the same ModP value as evaluating the
  expression. Hence, if two expressions have definitionally
  equal normal forms (checked by `rfl` after kernel computation),
  their ModP values are equal — for ALL values of the variables,
  not just concrete ones. This is what `decide` / `simp` cannot
  do for abstract points.

  Scope, honestly stated:
  * PROVED here: MPow and its addition law, the four-term
    rearrangement lemmas, monomial / polynomial evaluation
    lemmas, insertion and sorting preserve evaluation,
    polynomial multiplication preserves evaluation, and
    `norm_correct` for expressions built from variables,
    constants, addition and multiplication. Subtraction is
    encoded by multiplication by the constant -1, so no
    separate negation constructor is needed.
  * NOT proved here: this file alone does not prove Edwards
    closure; closure is proved in EdwardsClosure.lean using
    this normaliser plus an explicit certificate (see that file).
  * No `sorry`, no new axioms are introduced. No private key,
    secret scalar value, or signature is created or disclosed.
-/

import NuminaAuth.ModPField

namespace PolyNorm7

open ModPField

/-- Powers in ModP, by repeated multiplication. -/
def MPow (a : ModP) : Nat → ModP
  | 0 => ModP.one
  | n + 1 => ModP.mul a (MPow a n)

theorem MPow_zero (a : ModP) : MPow a 0 = ModP.one := rfl

theorem MPow_succ (a : ModP) (n : Nat) :
    MPow a (n + 1) = ModP.mul a (MPow a n) := rfl

/-- Swap the first two factors: a * (x * y) = x * (a * y). -/
theorem mul_left_swap (a x y : ModP) :
    ModP.mul a (ModP.mul x y) = ModP.mul x (ModP.mul a y) := by
  calc ModP.mul a (ModP.mul x y)
      = ModP.mul (ModP.mul a x) y := (ModP.mul_assoc a x y).symm
    _ = ModP.mul (ModP.mul x a) y := by rw [ModP.mul_comm a x]
    _ = ModP.mul x (ModP.mul a y) := ModP.mul_assoc x a y

/-- Four-term rearrangement: (a*b)*(c*d) = (a*c)*(b*d). -/
theorem mul_mul_comm4 (a b c d : ModP) :
    ModP.mul (ModP.mul a b) (ModP.mul c d) =
      ModP.mul (ModP.mul a c) (ModP.mul b d) := by
  calc ModP.mul (ModP.mul a b) (ModP.mul c d)
      = ModP.mul a (ModP.mul b (ModP.mul c d)) :=
        ModP.mul_assoc a b (ModP.mul c d)
    _ = ModP.mul a (ModP.mul (ModP.mul b c) d) := by
        rw [ModP.mul_assoc b c d]
    _ = ModP.mul a (ModP.mul (ModP.mul c b) d) := by
        rw [ModP.mul_comm b c]
    _ = ModP.mul a (ModP.mul c (ModP.mul b d)) := by
        rw [ModP.mul_assoc c b d]
    _ = ModP.mul (ModP.mul a c) (ModP.mul b d) :=
        (ModP.mul_assoc a c (ModP.mul b d)).symm

/-- Cross rearrangement: (a*b)*(c*d) = (a*d)*(b*c). -/
theorem mul_mul_cross (a b c d : ModP) :
    ModP.mul (ModP.mul a b) (ModP.mul c d) =
      ModP.mul (ModP.mul a d) (ModP.mul b c) := by
  calc ModP.mul (ModP.mul a b) (ModP.mul c d)
      = ModP.mul (ModP.mul a b) (ModP.mul d c) := by
        rw [ModP.mul_comm c d]
    _ = ModP.mul (ModP.mul a d) (ModP.mul b c) :=
        mul_mul_comm4 a b d c

/-- Powers add exponents. -/
theorem MPow_add (a : ModP) (m n : Nat) :
    MPow a (m + n) = ModP.mul (MPow a m) (MPow a n) := by
  induction n with
  | zero =>
      show MPow a m = ModP.mul (MPow a m) ModP.one
      exact (ModP.mul_one (MPow a m)).symm
  | succ n ih =>
      calc MPow a (m + (n + 1))
          = ModP.mul a (MPow a (m + n)) := rfl
        _ = ModP.mul a (ModP.mul (MPow a m) (MPow a n)) := by rw [ih]
        _ = ModP.mul (MPow a m) (ModP.mul a (MPow a n)) :=
            mul_left_swap a (MPow a m) (MPow a n)
        _ = ModP.mul (MPow a m) (MPow a (n + 1)) := rfl

/-- Exponent tuple for the five variables (x1, y1, x2, y2, d). -/
structure Exp where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  e6 : Nat
deriving DecidableEq, Repr

def expZero : Exp := ⟨0, 0, 0, 0, 0, 0, 0⟩

def expAdd (a b : Exp) : Exp :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4, a.e5 + b.e5, a.e6 + b.e6⟩

/-- Lexicographic order on exponents, as a Bool. Sorting
    correctness is NOT needed for the evaluation lemmas below:
    insertion preserves evaluation for any list, and sorting
    is only used to make normal forms canonical, which is
    checked by computation (`rfl`) at each use site. -/
def expLt (a b : Exp) : Bool :=
  if a.e0 < b.e0 then true
  else if b.e0 < a.e0 then false
  else if a.e1 < b.e1 then true
  else if b.e1 < a.e1 then false
  else if a.e2 < b.e2 then true
  else if b.e2 < a.e2 then false
  else if a.e3 < b.e3 then true
  else if b.e3 < a.e3 then false
  else if a.e4 < b.e4 then true
  else if b.e4 < a.e4 then false
  else if a.e5 < b.e5 then true
  else if b.e5 < a.e5 then false
  else if a.e6 < b.e6 then true
  else false

/-- A monomial: a ModP coefficient and an exponent tuple. -/
structure Mono where
  coeff : ModP
  exp : Exp

def monoMul (m n : Mono) : Mono :=
  ⟨ModP.mul m.coeff n.coeff, expAdd m.exp n.exp⟩

/-- The seven variables. -/
inductive V where
  | x1 | y1 | x2 | y2 | x3 | y3 | d
deriving DecidableEq, Repr

def varExp : V → Exp
  | V.x1 => ⟨1, 0, 0, 0, 0, 0, 0⟩
  | V.y1 => ⟨0, 1, 0, 0, 0, 0, 0⟩
  | V.x2 => ⟨0, 0, 1, 0, 0, 0, 0⟩
  | V.y2 => ⟨0, 0, 0, 1, 0, 0, 0⟩
  | V.x3 => ⟨0, 0, 0, 0, 1, 0, 0⟩
  | V.y3 => ⟨0, 0, 0, 0, 0, 1, 0⟩
  | V.d => ⟨0, 0, 0, 0, 0, 0, 1⟩

def varsList (vars : V → ModP) : List ModP :=
  [vars V.x1, vars V.y1, vars V.x2, vars V.y2, vars V.x3, vars V.y3, vars V.d]

def expList (e : Exp) : List Nat := [e.e0, e.e1, e.e2, e.e3, e.e4, e.e5, e.e6]

/-- Product of (variable ^ exponent) pairs. -/
def prodPows : List (ModP × Nat) → ModP
  | [] => ModP.one
  | (v, e) :: t => ModP.mul (MPow v e) (prodPows t)

/-- Pointwise exponent addition for two pair-lists (same variables). -/
def sumLists : List (ModP × Nat) → List (ModP × Nat) → List (ModP × Nat)
  | [], _ => []
  | _, [] => []
  | (v, e) :: t, (_, f) :: s => (v, e + f) :: sumLists t s

/-- Product over a zipped variable/exponent list, with exponents
    added pointwise, is the product of the two products. -/
theorem prodPows_zip_add (vs : List ModP) (es1 es2 : List Nat)
    (h1 : es1.length = vs.length) (h2 : es2.length = vs.length) :
    prodPows (sumLists (List.zip vs es1) (List.zip vs es2)) =
      ModP.mul (prodPows (List.zip vs es1)) (prodPows (List.zip vs es2)) := by
  induction vs generalizing es1 es2 with
  | nil =>
      cases es1 with
      | nil =>
          cases es2 with
          | nil => simp [sumLists, prodPows, ModP.mul_one]
          | cons _ _ => simp at h2
      | cons _ _ => simp at h1
  | cons v vs ih =>
      cases es1 with
      | nil => simp at h1
      | cons e1 es1 =>
          cases es2 with
          | nil => simp at h2
          | cons e2 es2 =>
              have ht1 : es1.length = vs.length := Nat.succ.inj h1
              have ht2 : es2.length = vs.length := Nat.succ.inj h2
              calc prodPows (sumLists (List.zip (v :: vs) (e1 :: es1))
                    (List.zip (v :: vs) (e2 :: es2)))
                  = ModP.mul (MPow v (e1 + e2))
                      (prodPows (sumLists (List.zip vs es1) (List.zip vs es2))) := rfl
                _ = ModP.mul (MPow v (e1 + e2))
                      (ModP.mul (prodPows (List.zip vs es1))
                        (prodPows (List.zip vs es2))) := by rw [ih es1 es2 ht1 ht2]
                _ = ModP.mul (ModP.mul (MPow v e1) (MPow v e2))
                      (ModP.mul (prodPows (List.zip vs es1))
                        (prodPows (List.zip vs es2))) := by rw [MPow_add]
                _ = ModP.mul (ModP.mul (MPow v e1) (prodPows (List.zip vs es1)))
                      (ModP.mul (MPow v e2) (prodPows (List.zip vs es2))) :=
                    mul_mul_comm4 _ _ _ _
                _ = ModP.mul (prodPows (List.zip (v :: vs) (e1 :: es1)))
                      (prodPows (List.zip (v :: vs) (e2 :: es2))) := rfl

/-- Evaluation of a monomial: coefficient times the variable powers. -/
def evalMono (vars : V → ModP) (m : Mono) : ModP :=
  ModP.mul m.coeff (prodPows (List.zip (varsList vars) (expList m.exp)))

theorem evalMono_mul (vars : V → ModP) (m n : Mono) :
    evalMono vars (monoMul m n) =
      ModP.mul (evalMono vars m) (evalMono vars n) := by
  have hzip : List.zip (varsList vars) (expList (expAdd m.exp n.exp)) =
      sumLists (List.zip (varsList vars) (expList m.exp))
        (List.zip (varsList vars) (expList n.exp)) := rfl
  have hl1 : (expList m.exp).length = (varsList vars).length := rfl
  have hl2 : (expList n.exp).length = (varsList vars).length := rfl
  calc evalMono vars (monoMul m n)
      = ModP.mul (ModP.mul m.coeff n.coeff)
          (prodPows (List.zip (varsList vars) (expList (expAdd m.exp n.exp)))) := rfl
    _ = ModP.mul (ModP.mul m.coeff n.coeff)
          (ModP.mul (prodPows (List.zip (varsList vars) (expList m.exp)))
            (prodPows (List.zip (varsList vars) (expList n.exp)))) := by
        rw [hzip, prodPows_zip_add _ _ _ hl1 hl2]
    _ = ModP.mul (ModP.mul m.coeff (prodPows (List.zip (varsList vars) (expList m.exp))))
          (ModP.mul n.coeff (prodPows (List.zip (varsList vars) (expList n.exp)))) :=
        mul_mul_comm4 _ _ _ _
    _ = ModP.mul (evalMono vars m) (evalMono vars n) := rfl

/-- Evaluation of a polynomial: sum of its monomials. -/
def evalPoly (vars : V → ModP) : List Mono → ModP
  | [] => ModP.zero
  | m :: p => ModP.add (evalMono vars m) (evalPoly vars p)

theorem evalPoly_append (vars : V → ModP) (p q : List Mono) :
    evalPoly vars (p ++ q) =
      ModP.add (evalPoly vars p) (evalPoly vars q) := by
  induction p with
  | nil => simp [evalPoly, ModP.zero_add]
  | cons m p ih =>
      calc evalPoly vars ((m :: p) ++ q)
          = ModP.add (evalMono vars m) (evalPoly vars (p ++ q)) := rfl
        _ = ModP.add (evalMono vars m)
              (ModP.add (evalPoly vars p) (evalPoly vars q)) := by rw [ih]
        _ = ModP.add (ModP.add (evalMono vars m) (evalPoly vars p))
              (evalPoly vars q) := (ModP.add_assoc _ _ _).symm
        _ = ModP.add (evalPoly vars (m :: p)) (evalPoly vars q) := rfl

/-- Insert a monomial into a list, merging like terms and dropping
    a merged term whose coefficient is zero. Evaluation is
    preserved for ANY input list (sortedness is not assumed). -/
def insertMono (m : Mono) : List Mono → List Mono
  | [] => [m]
  | h :: t =>
      if expLt m.exp h.exp then m :: h :: t
      else if m.exp = h.exp then
        if (ModP.add m.coeff h.coeff).val = 0 then t
        else ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t
      else h :: insertMono m t

theorem evalPoly_insert (vars : V → ModP) (m : Mono) (p : List Mono) :
    evalPoly vars (insertMono m p) =
      ModP.add (evalMono vars m) (evalPoly vars p) := by
  induction p with
  | nil => rfl
  | cons h t ih =>
      by_cases hlt : expLt m.exp h.exp = true
      · have hIns : insertMono m (h :: t) = m :: h :: t := by
          simp [insertMono, hlt]
        rw [hIns]
        rfl
      · by_cases heq : m.exp = h.exp
        · by_cases hzero : (ModP.add m.coeff h.coeff).val = 0
          · have hIns : insertMono m (h :: t) = t := by
              show (if expLt m.exp h.exp then m :: h :: t
                else if m.exp = h.exp then
                  if (ModP.add m.coeff h.coeff).val = 0 then t
                  else ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t
                else h :: insertMono m t) = t
              rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left hzero]
            rw [hIns]
            have hprod : prodPows (List.zip (varsList vars) (expList h.exp)) =
                prodPows (List.zip (varsList vars) (expList m.exp)) := by
              rw [← heq]
            have hsum : ModP.add (evalMono vars m) (evalMono vars h) = ModP.zero := by
              have h1 : evalMono vars h =
                  ModP.mul h.coeff (prodPows (List.zip (varsList vars) (expList m.exp))) := by
                show ModP.mul h.coeff (prodPows (List.zip (varsList vars) (expList h.exp))) = _
                rw [hprod]
              have hm : evalMono vars m =
                  ModP.mul m.coeff (prodPows (List.zip (varsList vars) (expList m.exp))) := rfl
              have h2 : ModP.add (evalMono vars m) (evalMono vars h) =
                  ModP.mul (ModP.add m.coeff h.coeff)
                    (prodPows (List.zip (varsList vars) (expList m.exp))) := by
                rw [hm, h1]
                exact (ModP.right_distrib _ _ _).symm
              rw [h2]
              have hcoeff : ModP.add m.coeff h.coeff = ModP.zero := by
                apply Subtype.ext
                show (ModP.add m.coeff h.coeff).val = ModP.zero.val
                exact hzero
              rw [hcoeff, ModP.zero_mul]
            calc evalPoly vars t
                = ModP.add ModP.zero (evalPoly vars t) := (ModP.zero_add _).symm
              _ = ModP.add (ModP.add (evalMono vars m) (evalMono vars h))
                    (evalPoly vars t) := by rw [hsum]
              _ = ModP.add (evalMono vars m)
                    (ModP.add (evalMono vars h) (evalPoly vars t)) :=
                  ModP.add_assoc _ _ _
              _ = ModP.add (evalMono vars m) (evalPoly vars (h :: t)) := rfl
          · have hIns : insertMono m (h :: t) =
                ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t := by
              show (if expLt m.exp h.exp then m :: h :: t
                else if m.exp = h.exp then
                  if (ModP.add m.coeff h.coeff).val = 0 then t
                  else ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t
                else h :: insertMono m t) =
                ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t
              rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right hzero]
            rw [hIns]
            have hprod : prodPows (List.zip (varsList vars) (expList h.exp)) =
                prodPows (List.zip (varsList vars) (expList m.exp)) := by
              rw [← heq]
            have hmerged : evalMono vars ⟨ModP.add m.coeff h.coeff, m.exp⟩ =
                ModP.add (evalMono vars m) (evalMono vars h) := by
              have hm : evalMono vars m =
                  ModP.mul m.coeff (prodPows (List.zip (varsList vars) (expList m.exp))) := rfl
              have h1 : evalMono vars h =
                  ModP.mul h.coeff (prodPows (List.zip (varsList vars) (expList m.exp))) := by
                show ModP.mul h.coeff (prodPows (List.zip (varsList vars) (expList h.exp))) = _
                rw [hprod]
              show ModP.mul (ModP.add m.coeff h.coeff)
                  (prodPows (List.zip (varsList vars) (expList m.exp))) = _
              rw [hm, h1]
              exact ModP.right_distrib _ _ _
            calc evalPoly vars (⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t)
                = ModP.add (evalMono vars ⟨ModP.add m.coeff h.coeff, m.exp⟩)
                    (evalPoly vars t) := rfl
              _ = ModP.add (ModP.add (evalMono vars m) (evalMono vars h))
                    (evalPoly vars t) := by rw [hmerged]
              _ = ModP.add (evalMono vars m)
                    (ModP.add (evalMono vars h) (evalPoly vars t)) :=
                  ModP.add_assoc _ _ _
              _ = ModP.add (evalMono vars m) (evalPoly vars (h :: t)) := rfl
        · have hIns : insertMono m (h :: t) = h :: insertMono m t := by
            show (if expLt m.exp h.exp then m :: h :: t
              else if m.exp = h.exp then
                if (ModP.add m.coeff h.coeff).val = 0 then t
                else ⟨ModP.add m.coeff h.coeff, m.exp⟩ :: t
              else h :: insertMono m t) = h :: insertMono m t
            rw [ite_eq_right hlt, ite_eq_right heq]
          rw [hIns]
          calc evalPoly vars (h :: insertMono m t)
              = ModP.add (evalMono vars h) (evalPoly vars (insertMono m t)) := rfl
            _ = ModP.add (evalMono vars h)
                  (ModP.add (evalMono vars m) (evalPoly vars t)) := by rw [ih]
            _ = ModP.add (ModP.add (evalMono vars h) (evalMono vars m))
                  (evalPoly vars t) := (ModP.add_assoc _ _ _).symm
            _ = ModP.add (ModP.add (evalMono vars m) (evalMono vars h))
                  (evalPoly vars t) := by rw [ModP.add_comm (evalMono vars h) (evalMono vars m)]
            _ = ModP.add (evalMono vars m)
                  (ModP.add (evalMono vars h) (evalPoly vars t)) :=
                ModP.add_assoc _ _ _
            _ = ModP.add (evalMono vars m) (evalPoly vars (h :: t)) := rfl

/-- Sort (insertion sort) a polynomial, merging like terms. -/
def sortCombine : List Mono → List Mono
  | [] => []
  | m :: p => insertMono m (sortCombine p)

theorem evalPoly_sortCombine (vars : V → ModP) (p : List Mono) :
    evalPoly vars (sortCombine p) = evalPoly vars p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
      calc evalPoly vars (sortCombine (m :: p))
          = evalPoly vars (insertMono m (sortCombine p)) := rfl
        _ = ModP.add (evalMono vars m) (evalPoly vars (sortCombine p)) :=
            evalPoly_insert vars m (sortCombine p)
        _ = ModP.add (evalMono vars m) (evalPoly vars p) := by rw [ih]
        _ = evalPoly vars (m :: p) := rfl

/-- Polynomial multiplication: pairwise monomial products. -/
def polyMul : List Mono → List Mono → List Mono
  | [], _ => []
  | m :: p, q => (q.map (monoMul m)) ++ polyMul p q

theorem evalPoly_map_monoMul (vars : V → ModP) (m : Mono) (q : List Mono) :
    evalPoly vars (q.map (monoMul m)) =
      ModP.mul (evalMono vars m) (evalPoly vars q) := by
  induction q with
  | nil => simp [evalPoly, ModP.mul_zero_val]
  | cons n q ih =>
      calc evalPoly vars ((n :: q).map (monoMul m))
          = ModP.add (evalMono vars (monoMul m n))
              (evalPoly vars (q.map (monoMul m))) := rfl
        _ = ModP.add (ModP.mul (evalMono vars m) (evalMono vars n))
              (ModP.mul (evalMono vars m) (evalPoly vars q)) := by
            rw [evalMono_mul, ih]
        _ = ModP.mul (evalMono vars m)
              (ModP.add (evalMono vars n) (evalPoly vars q)) :=
            (ModP.left_distrib _ _ _).symm
        _ = ModP.mul (evalMono vars m) (evalPoly vars (n :: q)) := rfl

theorem evalPoly_polyMul (vars : V → ModP) (p q : List Mono) :
    evalPoly vars (polyMul p q) =
      ModP.mul (evalPoly vars p) (evalPoly vars q) := by
  induction p with
  | nil => simp [polyMul, evalPoly, ModP.zero_mul]
  | cons m p ih =>
      calc evalPoly vars (polyMul (m :: p) q)
          = evalPoly vars ((q.map (monoMul m)) ++ polyMul p q) := rfl
        _ = ModP.add (evalPoly vars (q.map (monoMul m)))
              (evalPoly vars (polyMul p q)) := evalPoly_append _ _ _
        _ = ModP.add (ModP.mul (evalMono vars m) (evalPoly vars q))
              (ModP.mul (evalPoly vars p) (evalPoly vars q)) := by
            rw [evalPoly_map_monoMul, ih]
        _ = ModP.mul (ModP.add (evalMono vars m) (evalPoly vars p))
              (evalPoly vars q) := (ModP.right_distrib _ _ _).symm
        _ = ModP.mul (evalPoly vars (m :: p)) (evalPoly vars q) := rfl

/-- Polynomial expressions: variables, constants, addition,
    multiplication. Negation is encoded as multiplication by
    the constant -1. -/
inductive Expr where
  | var : V → Expr
  | const : ModP → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def evalExpr (vars : V → ModP) : Expr → ModP
  | Expr.var v => vars v
  | Expr.const c => c
  | Expr.add e1 e2 => ModP.add (evalExpr vars e1) (evalExpr vars e2)
  | Expr.mul e1 e2 => ModP.mul (evalExpr vars e1) (evalExpr vars e2)

def normExpr : Expr → List Mono
  | Expr.var v => [⟨ModP.one, varExp v⟩]
  | Expr.const c => if c.val = 0 then [] else [⟨c, expZero⟩]
  | Expr.add e1 e2 => sortCombine (normExpr e1 ++ normExpr e2)
  | Expr.mul e1 e2 => sortCombine (polyMul (normExpr e1) (normExpr e2))

/-- The normaliser is correct: evaluating the normal form of an
    expression gives the same ModP value as evaluating it. -/
theorem norm_correct (vars : V → ModP) (e : Expr) :
    evalPoly vars (normExpr e) = evalExpr vars e := by
  induction e with
  | var v =>
      cases v <;>
        simp [normExpr, evalPoly, evalMono, varsList, expList, varExp,
          prodPows, MPow, ModP.mul_one, ModP.one_mul, ModP.add_zero, evalExpr]
  | const c =>
      by_cases hc : c.val = 0
      · have hcz : c = ModP.zero := by
          apply Subtype.ext
          show c.val = ModP.zero.val
          exact hc
        simp [normExpr, hcz, evalPoly, evalExpr, ModP.val_zero]
      · simp [normExpr, hc, evalPoly, evalMono, varsList, expList, expZero,
          prodPows, MPow, ModP.mul_one, ModP.add_zero, evalExpr]
  | add e1 e2 ih1 ih2 =>
      calc evalPoly vars (normExpr (Expr.add e1 e2))
          = evalPoly vars (sortCombine (normExpr e1 ++ normExpr e2)) := rfl
        _ = evalPoly vars (normExpr e1 ++ normExpr e2) :=
            evalPoly_sortCombine vars _
        _ = ModP.add (evalPoly vars (normExpr e1)) (evalPoly vars (normExpr e2)) :=
            evalPoly_append vars _ _
        _ = ModP.add (evalExpr vars e1) (evalExpr vars e2) := by rw [ih1, ih2]
        _ = evalExpr vars (Expr.add e1 e2) := rfl
  | mul e1 e2 ih1 ih2 =>
      calc evalPoly vars (normExpr (Expr.mul e1 e2))
          = evalPoly vars (sortCombine (polyMul (normExpr e1) (normExpr e2))) := rfl
        _ = evalPoly vars (polyMul (normExpr e1) (normExpr e2)) :=
            evalPoly_sortCombine vars _
        _ = ModP.mul (evalPoly vars (normExpr e1)) (evalPoly vars (normExpr e2)) :=
            evalPoly_polyMul vars _ _
        _ = ModP.mul (evalExpr vars e1) (evalExpr vars e2) := by rw [ih1, ih2]
        _ = evalExpr vars (Expr.mul e1 e2) := rfl

/-- Consequence used at every application site: if two expressions
    have equal normal forms, their values are equal for every
    assignment of the variables. -/
theorem eval_eq_of_norm_eq (vars : V → ModP) (e1 e2 : Expr)
    (h : normExpr e1 = normExpr e2) :
    evalExpr vars e1 = evalExpr vars e2 := by
  rw [← norm_correct vars e1, ← norm_correct vars e2, h]

end PolyNorm7
