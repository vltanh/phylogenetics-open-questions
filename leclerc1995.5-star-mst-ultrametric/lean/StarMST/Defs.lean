import Mathlib

/-!
Definitions for the star-MST/ultrametric reduction.
This is a source-reviewed, UNCOMPILED proof draft. No kernel check is claimed.
-/
-- BEGIN SHARED DEFINITIONS
namespace StarMST

open scoped BigOperators

variable {α : Type*}

structure Dissimilarity (d : α → α → ℝ) : Prop where
  diagonal : ∀ i, d i i = 0
  symmetry : ∀ i j, d i j = d j i
  nonnegative : ∀ i j, 0 ≤ d i j

structure Ultrametric (u : α → α → ℝ) : Prop extends Dissimilarity u where
  strong : ∀ i j k, u i j ≤ max (u i k) (u k j)

structure TreeMetric (t : α → α → ℝ) : Prop extends Dissimilarity t where
  triangle : ∀ i j k, t i j ≤ t i k + t k j
  fourPoint : ∀ i j k l,
    t i j + t k l ≤ max (t i k + t j l) (t i l + t j k)

/-- Off-diagonal bounds; diagonal entries are always treated separately. -/
def InRange (lo hi : ℝ) (u : α → α → ℝ) : Prop :=
  ∀ i j, i ≠ j → lo ≤ u i j ∧ u i j ≤ hi

/-- Add one labelled taxon `none`, at distance r from every old taxon. -/
def extend (r : ℝ) (u : α → α → ℝ) : Option α → Option α → ℝ
  | none, none => 0
  | none, some _ => r
  | some _, none => r
  | some i, some j => u i j

def restrict (t : Option α → Option α → ℝ) : α → α → ℝ :=
  fun i j => t (some i) (some j)

/-- The numerical cycle condition characterizing a prescribed equal-spoke star MST. -/
def StarCycle (r : ℝ) (u : α → α → ℝ) : Prop :=
  ∀ i j, i ≠ j → r ≤ u i j

/-- Tree metric, fixed spokes, and the prescribed-star MST cycle condition. -/
def StarFeasible (r : ℝ) (t : Option α → Option α → ℝ) : Prop :=
  TreeMetric t ∧ (∀ i, t none (some i) = r) ∧ StarCycle r (restrict t)

/-- Every oriented spanning tree is a loop-free parent assignment.
The comparison below is stronger: it also permits assignments containing cycles. -/
def LoopFree (p : α → Option α) : Prop := ∀ i, p i ≠ some i

noncomputable def parentCost [Fintype α]
    (t : Option α → Option α → ℝ) (p : α → Option α) : ℝ :=
  ∑ i, t (some i) (p i)

noncomputable def cost [Fintype α] (w d u : α → α → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (u i j - d i j) ^ 2

def extendedWeights (w : α → α → ℝ) : Option α → Option α → ℝ
  | some i, some j => w i j
  | _, _ => 1

noncomputable def clip (lo hi x : ℝ) : ℝ := max lo (min hi x)

noncomputable def mapOff [DecidableEq α] (f : ℝ → ℝ)
    (u : α → α → ℝ) : α → α → ℝ :=
  fun i j => if i = j then 0 else f (u i j)

noncomputable def clipped [DecidableEq α] (lo hi : ℝ)
    (u : α → α → ℝ) : α → α → ℝ := mapOff (clip lo hi) u

noncomputable def affine [DecidableEq α] (c s : ℝ)
    (u : α → α → ℝ) : α → α → ℝ := mapOff (fun x => c + s * x) u

noncomputable def recover [DecidableEq α] (c s : ℝ)
    (u : α → α → ℝ) : α → α → ℝ := mapOff (fun x => (x - c) / s) u

end StarMST
-- END SHARED DEFINITIONS
