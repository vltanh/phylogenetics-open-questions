import Mathlib

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace YuleDaughterLimits

inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq

abbrev Toll := ℕ → ℕ → ℝ

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .node left right => left.leaves + right.leaves

theorem Tree.leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t with
  | leaf => decide
  | node l r hl hr =>
    simp only [Tree.leaves]
    omega

private def shapesWithinDepth : ℕ → Finset Tree
  | 0 => {Tree.leaf}
  | n + 1 => insert Tree.leaf ((shapesWithinDepth n ×ˢ shapesWithinDepth n).image
      (fun (l,r) => Tree.node l r))

private theorem mem_shapesWithinDepth (n : ℕ) (t : Tree) (h : t.leaves ≤ n) :
    t ∈ shapesWithinDepth n := by
  induction n generalizing t with
  | zero =>
    have hpos := t.leaves_pos
    omega
  | succ n ih =>
    cases t with
    | leaf => simp [shapesWithinDepth]
    | node l r =>
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      simp only [Tree.leaves] at h
      have left := ih l (by omega)
      have right := ih r (by omega)
      rw [shapesWithinDepth]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(l,r), Finset.mem_product.mpr ⟨left,right⟩, rfl⟩)

noncomputable def Tree.total (g : Toll) : Tree → ℝ
  | .leaf => 0
  | .node left right =>
      g left.leaves right.leaves + left.total g + right.total g

noncomputable def Tree.weight : Tree → ℝ
  | .leaf => 1
  | .node left right =>
      left.weight * right.weight / (↑(left.leaves + right.leaves) - 1)

structure ShapeIndex where
  shapes : ℕ → Finset Tree
  complete : ∀ (n : ℕ) (t : Tree), t ∈ shapes n ↔ t.leaves = n

/-- Enumerate each finite shape set by restricting a depth-bounded enumeration. -/
def ShapeIndex.ordered : ShapeIndex where
  shapes n := (shapesWithinDepth n).filter (fun t => t.leaves = n)
  complete n t := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨mem_shapesWithinDepth n t h.le, h⟩⟩

noncomputable def expectation (trees : ShapeIndex) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  ∑ t ∈ trees.shapes n, t.weight * f t

noncomputable def covariance (trees : ShapeIndex) (n : ℕ) (g k : Toll) : ℝ :=
  expectation trees n (fun t => t.total g * t.total k) -
    expectation trees n (Tree.total g) * expectation trees n (Tree.total k)

noncomputable def daughter (a : ℕ × ℕ) : Toll :=
  fun i j => if min i j = a.1 ∧ max i j = a.2 then 1 else 0

noncomputable def splitAverage (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 n, f i) / (↑n - 1)

noncomputable def transfer (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n + 2 * n * (∑ m ∈ Finset.Ico 2 n, a m / ((m : ℝ) * (m + 1)))

noncomputable def rootToll (g : Toll) (n : ℕ) : ℝ :=
  splitAverage n (fun i => g i (n - i))

noncomputable def mean (g : Toll) : ℕ → ℝ := transfer (rootToll g)

noncomputable def innovation (g : Toll) (n i : ℕ) : ℝ :=
  g i (n - i) + mean g i + mean g (n - i) - mean g n

noncomputable def rootCovariance (g k : Toll) (n : ℕ) : ℝ :=
  splitAverage n (fun i => innovation g n i * innovation k n i)

def size (a : ℕ × ℕ) : ℕ := a.1 + a.2

def Valid (a : ℕ × ℕ) : Prop := 0 < a.1 ∧ a.1 ≤ a.2

noncomputable def rootProbability (a : ℕ × ℕ) : ℝ :=
  (if a.1 = a.2 then 1 else 2) / (↑(size a) - 1)

noncomputable def defect (a : ℕ × ℕ) (u : ℕ) : ℝ :=
  mean (daughter a) u - 2 * rootProbability a * u / (↑(size a) * (size a + 1))

noncomputable def slope (a b : ℕ × ℕ) : ℝ :=
  let t := size a + size b
  (∑ m ∈ Finset.Icc 2 t,
      2 * rootCovariance (daughter a) (daughter b) m / ((m : ℝ) * (m + 1))) +
    (2 * ∑ u ∈ Finset.Icc 1 (min (size a) (size b)), defect a u * defect b u) /
      ((t : ℝ) * (t + 1))

noncomputable def centeredProfile (α : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  let p := ∫ x in (0 : ℝ)..1, φ x
  if α = 1 then
    φ u + 2 * p * (u * Real.log u + (1 - u) * Real.log (1 - u))
  else
    φ u + (α + 1) * p / (α - 1) * (u ^ α + (1 - u) ^ α - 1)

def Symmetric (g : Toll) : Prop := ∀ i j, g i j = g j i

def HasProfile (g : Toll) (α : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 1) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = φ (1 - u)) ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Ico 1 n,
    |g i (n - i) / (n : ℝ) ^ α - φ (i / (n : ℝ))| < ε

def BoundedGrowth (g : Toll) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, i ∈ Finset.Ico 1 n →
    |g i (n - i)| ≤ C * (n : ℝ) ^ α

structure Family (d : ℕ) where
  toll : Fin d → Toll
  exponent : Fin d → ℝ
  profile : Fin d → ℝ → ℝ
  symmetric : ∀ a, Symmetric (toll a)
  nonnegative_exponent : ∀ a, 0 ≤ exponent a
  low : ∀ a, exponent a < 1 / 2 → BoundedGrowth (toll a) (exponent a)
  high : ∀ a, 1 / 2 ≤ exponent a → HasProfile (toll a) (exponent a) (profile a)

noncomputable def Family.h {d : ℕ} (family : Family d) (a : Fin d) (u : ℝ) : ℝ :=
  centeredProfile (family.exponent a) (family.profile a) u

noncomputable def Family.normalization {d : ℕ} (family : Family d) (a : Fin d) (n : ℕ) : ℝ :=
  if family.exponent a < 1 / 2 then Real.sqrt n
  else if family.exponent a = 1 / 2 then Real.sqrt (n * Real.log n)
  else (n : ℝ) ^ family.exponent a

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

noncomputable def characteristic {d : ℕ} (μ : Measure (Fin d → ℝ))
    (t : Fin d → ℝ) : ℂ :=
  ∫ x, phase (∑ a, t a * x a) ∂μ

noncomputable def treeCharacteristic {d : ℕ} (trees : ShapeIndex) (n : ℕ)
    (family : Family d) (t : Fin d → ℝ) : ℂ :=
  ∑ tree ∈ trees.shapes n, (tree.weight : ℂ) *
    phase (∑ a, t a * (tree.total (family.toll a) - mean (family.toll a) n) /
                 family.normalization a n)

noncomputable def Family.gaussianCovariance {d : ℕ} (family : Family d) (a b : Fin d) : ℝ :=
  if family.exponent a < 1 / 2 ∧ family.exponent b < 1 / 2 then
    ∑' m : ℕ, if m < 2 then 0 else
      2 * rootCovariance (family.toll a) (family.toll b) m / ((m : ℝ) * (m + 1))
  else if family.exponent a = 1 / 2 ∧ family.exponent b = 1 / 2 then
    2 * ∫ u in (0 : ℝ)..1, family.h a u * family.h b u
  else 0

noncomputable def Family.cascadeCovariance {d : ℕ} (family : Family d) (a b : Fin d) : ℝ :=
  if 1 / 2 < family.exponent a ∧ 1 / 2 < family.exponent b then
    (∫ u in (0 : ℝ)..1, family.h a u * family.h b u) /
      (1 - 2 / (family.exponent a + family.exponent b + 1))
  else 0

def IsCascade {d : ℕ} (family : Family d) (μ : Measure (Fin d → ℝ)) : Prop :=
  let high (a : Fin d) := 1 / 2 < family.exponent a
  IsProbabilityMeasure μ ∧
  (∀ a, Integrable (fun x => (x a)^2) μ ∧ (∫ x, x a ∂μ) = 0) ∧
  (∀ᵐ x ∂μ, ∀ a, ¬ high a → x a = 0) ∧
  ∀ t, characteristic μ t =
    ∫ u in (0 : ℝ)..1,
       phase (∑ a, if high a then t a * family.h a u else 0) *
         characteristic μ (fun a => t a * u ^ family.exponent a) *
         characteristic μ (fun a => t a * (1 - u) ^ family.exponent a)

end YuleDaughterLimits
