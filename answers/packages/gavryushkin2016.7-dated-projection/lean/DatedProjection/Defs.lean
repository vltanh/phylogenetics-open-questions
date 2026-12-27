import Mathlib

/-! Definitions for the fixed-date projection. -/
open scoped BigOperators

noncomputable section

namespace DatedProjection

abbrev Height (α : Type*) := α → α → ℝ

structure IsTimeTree {α : Type*} (h : Height α) : Prop where
  diagonal : ∀ u, h u u = 0
  symmetric : ∀ u v, h u v = h v u
  nonnegative : ∀ u v, 0 ≤ h u v
  ultrametric : ∀ u v w, h u v ≤ max (h u w) (h w v)

def Feasible {α : Type*} (l : α → ℝ) (h : Height α) : Prop :=
  ∀ u v, u ≠ v → max (l u) (l v) ≤ h u v

noncomputable def dated {α : Type*} (l : α → ℝ) (h : Height α) : Height α := by
  classical
  exact fun u v => if u = v then 0 else max (h u v) (max (l u) (l v))

def clamp {ι : Type*} (a c : ι → ℝ) : ι → ℝ := fun i => max (a i) (c i)

def vecSq {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ := ∑ i, (a i)^2

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def matrixSq {d : ℕ} (A : Mat d) : ℝ := ∑ i, ∑ j, (A i j)^2

noncomputable def selected {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => x (σ i))

def chainCost {X : Type*} [PseudoMetricSpace X] (p : ℕ → X) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, dist (p i) (p (i+1))

def spanCost (a b t : ℝ) := max (t-a) 0 - max (t-b) 0

def charge {α : Type*} [DecidableEq α] (S A : Finset α) (w : ℝ) :=
  if S ⊆ A then w else 0

def levelCost {α β : Type*} [DecidableEq α] [Fintype β] (S : β → Finset α)
    (l : α → ℝ) (w : β → ℝ) (t : ℝ) (A : Finset α) :=
  (∑ i ∈ A, (2*t-l i)) - ∑ v, charge (S v) A (w v)

def ramp (a x : ℝ) : ℝ → ℝ := {t | t ≤ x}.indicator (fun t => 2*(t-a))

def hinge (a x t : ℝ) := ramp a (max a x) t - ramp a a t

def correctedLoss {α β : Type*} [Fintype α] [Fintype β]
    (l p : α → ℝ) (a b m : β → ℝ) :=
  (∑ i, ((p i-l i)^2+(p i)^2)) -
    ∑ v, ((max (m v-a v) 0)^2-(max (m v-b v) 0)^2)

def late {α : Type*} [Fintype α] (p : α → ℝ) (t : ℝ) := Finset.univ.filter (fun i => t ≤ p i)

end DatedProjection
