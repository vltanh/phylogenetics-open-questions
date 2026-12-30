module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix

namespace ThreeStateBlocksDraft

abbrev Row (n : ℕ) := Fin n → ℚ
abbrev Kernel (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def star (a b w : ℚ) : Kernel 3 :=
  !![1 - a, a * w, a * (1 - w); b, 1 - b, 0; b, 0, 1 - b]

def stationary (a b w : ℚ) : Row 3 :=
  ![b / (a+b), a*w / (a+b), a*(1-w) / (a+b)]

def baseline (a b : ℚ) : Kernel 2 :=
  !![1-a, a; b, 1-b]

def baselineStart (a b : ℚ) : Row 2 := ![b/(a+b), a/(a+b)]

def collapse (state : Fin 3) : Fin 2 := if state = 0 then 0 else 1

def emission {n : ℕ} (p : Row n) (symbol : Bool) (i : Fin n) : ℚ :=
  if symbol then p i else 1-p i

noncomputable def step {n : ℕ} (P : Kernel n) (p : Row n)
    (initial : Row n) (symbol : Bool) : Row n :=
  fun j => ∑ i, initial i * emission p symbol i * P i j

noncomputable def likelihood {n : ℕ} (pi : Row n) (P : Kernel n) (p : Row n)
    (word : List Bool) : ℚ :=
  ∑ i, (word.foldl (step P p) pi) i

def twoBits (i : Fin 4) : List Bool :=
  ![[false, false], [false, true], [true, false], [true, true]] i

noncomputable def probabilityBlock {n : ℕ} (pi : Row n) (P : Kernel n)
    (p : Row n) : Kernel 4 :=
  fun i j => likelihood pi P p (twoBits i ++ twoBits j)

def isStochastic {n : ℕ} (P : Kernel n) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, (∑ j, P i j) = 1

def positiveStationary {n : ℕ} (pi : Row n) (P : Kernel n) : Prop :=
  (∀ i, 0 < pi i) ∧ (∑ i, pi i) = 1 ∧ ∀ j, (∑ i, pi i * P i j) = pi j

def twoMomentRows (P : Kernel 3) (p : Row 3) (i : Fin 3) : Row 4 :=
  ![1, p i, (P.mulVec p) i, p i * (P.mulVec p) i]

structure StarParameter where
  a : ℚ
  b : ℚ
  w : ℚ
  mean : Row 3

def StarParameter.satelliteMean (z : StarParameter) : ℚ :=
  z.w * z.mean 1 + (1-z.w) * z.mean 2

def StarParameter.conditions (z : StarParameter) : Prop :=
  0 < z.a ∧ z.a < 1 ∧ 0 < z.b ∧ z.b < 1 ∧ 0 < z.w ∧ z.w < 1 ∧
    z.a + z.b ≠ 1 ∧ z.mean 1 < z.mean 2 ∧ z.mean 0 ≠ z.satelliteMean ∧
    (∀ i, 0 ≤ z.mean i ∧ z.mean i ≤ 1)

noncomputable def StarParameter.law (z : StarParameter) (word : List Bool) : ℚ :=
  likelihood (stationary z.a z.b z.w) (star z.a z.b z.w) z.mean word

def StarParameter.VA (z : StarParameter) : ℚ :=
  (stationary z.a z.b z.w 0) * (1-stationary z.a z.b z.w 0) *
    (z.mean 0 - z.satelliteMean)^2

def StarParameter.VB (z : StarParameter) : ℚ :=
  (1-stationary z.a z.b z.w 0) * z.w * (1-z.w) * (z.mean 1-z.mean 2)^2

noncomputable def StarParameter.covariance (z : StarParameter) (k : ℕ) : ℚ :=
  let pi := stationary z.a z.b z.w
  let μ := ∑ i, pi i * z.mean i
  let centered : Row 3 := fun i => z.mean i - μ
  ∑ i, pi i * centered i * (((star z.a z.b z.w)^k).mulVec centered) i

end ThreeStateBlocksDraft
