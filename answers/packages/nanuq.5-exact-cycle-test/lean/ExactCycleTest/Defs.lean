module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

abbrev Axis := Fin 3
abbrev CF := Axis → ℝ
abbrev Counts := Axis → ℕ

def simplex (p : CF) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

noncomputable def branch (i : Axis) (x : ℝ) : CF :=
  fun j => if i = j then x else (1 - x) / 2

def cycleNull (a : ℝ) (p : CF) : Prop :=
  ∃ i x, a ≤ x ∧ x ≤ 1 ∧ branch i x = p

structure TriangleParameters where
  gamma : ℝ
  x : Fin 4 → ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  x_pos : ∀ i, 0 < x i
  x_lt_one : ∀ i, x i < 1

noncomputable def threeCycle (i : Axis) (t : TriangleParameters) : CF :=
  let a := (1 - t.gamma)^2 * t.x 1 +
    t.gamma * (1 - t.gamma) * (3 - t.x 2) + t.gamma^2 * t.x 3
  branch i (1 - (2 / 3 : ℝ) * t.x 0 * a)

noncomputable def fourCycle (gamma u v : ℝ) : CF :=
  let z := ((1 - gamma) * u + gamma * v) / 3
  fun i => if i = 0 then z + (1 - gamma) * (1 - u)
    else if i = 1 then z + gamma * (1 - v) else z

noncomputable def likelihood (p : CF) (y : Counts) : ℝ :=
  ∏ i, p i ^ y i

noncomputable def empirical (n : ℕ) (y : Counts) : CF :=
  fun i => (y i : ℝ) / n

noncomputable def branchMLE (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) : ℝ :=
  likelihood (branch i (max a (empirical n y i))) y

noncomputable def ratio (a : ℝ) (n : ℕ) (y : Counts) : ℝ :=
  max (branchMLE a n y 0) (max (branchMLE a n y 1) (branchMLE a n y 2)) /
    likelihood (empirical n y) y

def row (n m j : ℕ) : Counts :=
  fun i => if i = 0 then m else if i = 1 then j else n - m - j

noncomputable def binom (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (n.choose m : ℝ) * x^m * (1 - x)^(n - m)

noncomputable def tailControls (a : ℝ) (n : ℕ) (s : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - m + 1),
    if ratio a n (row n m j) ≤ s then binom (n - m) (1 / 2) j else 0

noncomputable def trinomialTail (a : ℝ) (n : ℕ) (p : CF) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - m + 1),
    if ratio a n (row n m j) ≤ s then
      (n.choose m : ℝ) * ((n - m).choose j : ℝ) * likelihood p (row n m j)
    else 0

noncomputable def bernstein (n : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), b m * binom n x m

noncomputable def restrict (n : ℕ) (b : ℕ → ℝ) (l r : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n - k + 1), ∑ j ∈ Finset.range (k + 1),
    b (m + j) * binom (n - k) l m * binom k r j

noncomputable def lossL1 (p q : CF) : ℝ :=
  ∑ i, |p i - q i|

noncomputable def distanceToBranch (a : ℝ) (i : Axis) (p : CF) : ℝ :=
  lossL1 p (branch i (max a (p i)))

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : (∑ x, mass x) = 1

variable {X : Type*} [Fintype X]

noncomputable def tail (p : Law X) (score : X → ℝ) (threshold : ℝ) : ℝ :=
  ∑ x, if score x ≤ threshold then p.mass x else 0

noncomputable def weightedReject (a : ℝ) (values : X → ℝ) (p : Law X) : ℝ :=
  ∑ x, if values x ≤ a then p.mass x else 0

end ExactCycleTest
