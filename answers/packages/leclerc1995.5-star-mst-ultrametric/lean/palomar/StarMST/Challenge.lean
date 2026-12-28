import Mathlib

/-! Independent statement challenge. Only its theorem stubs contain `sorry`. -/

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

namespace StarMSTChallenge

open scoped BigOperators
open StarMST
variable {α : Type*}

theorem star_feasible_iff {r : ℝ} (hr : 0 ≤ r)
    (t : Option α → Option α → ℝ) :
    StarFeasible r t ↔
      Ultrametric (restrict t) ∧ InRange r (2*r) (restrict t) ∧
        t = extend r (restrict t) := by
  sorry

theorem star_parent_lower_bound [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : StarCycle r u) (p : α → Option α) (hp : LoopFree p) :
    parentCost (extend r u) (fun _ => none) ≤ parentCost (extend r u) p := by
  sorry

theorem star_parent_strict [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : ∀ i j, i ≠ j → r < u i j) (p : α → Option α)
    (hp : LoopFree p) (hne : p ≠ fun _ => none) :
    parentCost (extend r u) (fun _ => none) < parentCost (extend r u) p := by
  sorry

theorem exchange_improves [Fintype α] [DecidableEq α]
    {r : ℝ} {u : α → α → ℝ} {i j : α} (hij : i ≠ j) (h : u i j < r) :
    let p : α → Option α := fun k => if k = i then some j else none
    LoopFree p ∧ parentCost (extend r u) p < parentCost (extend r u) (fun _ => none) := by
  sorry

theorem cost_extend [Fintype α] (r : ℝ) (w d u : α → α → ℝ) :
    cost (extendedWeights w) (extend r d) (extend r u) = cost w d u := by
  sorry

theorem clip_correct [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d u : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (hu : Ultrametric u) :
    Ultrametric (clipped lo hi u) ∧ InRange lo hi (clipped lo hi u) ∧
      cost w d (clipped lo hi u) ≤ cost w d u := by
  sorry

theorem affine_ultrametric [DecidableEq α] {c s B : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) {u : α → α → ℝ}
    (hu : Ultrametric u) (hb : InRange 0 B u) :
    Ultrametric (affine c s u) ∧ InRange c (c+s*B) (affine c s u) := by
  sorry

theorem cost_affine [Fintype α] [DecidableEq α] (c s : ℝ)
    (w d u : α → α → ℝ) (hd : ∀ i, d i i = 0) (hu : ∀ i, u i i = 0) :
    cost w (affine c s d) (affine c s u) = s^2 * cost w d u := by
  sorry

theorem recover_affine [DecidableEq α] (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (u : α → α → ℝ) (hu : ∀ i, u i i = 0) :
    recover c s (affine c s u) = u := by
  sorry

theorem recover_correct [DecidableEq α] {c s B : ℝ} (hs : 0 < s)
    {v : α → α → ℝ} (hv : Ultrametric v) (hb : InRange c (c+s*B) v) :
    Ultrametric (recover c s v) ∧ InRange 0 B (recover c s v) ∧
      affine c s (recover c s v) = v := by
  sorry

theorem clip_decision_iff [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K := by
  sorry

theorem bounded_star_decision_iff [Fintype α] [DecidableEq α]
    {r lo hi : ℝ} (hr : 0 ≤ r) (hrlo : r ≤ lo) (hlohi : lo ≤ hi) (hhir : hi ≤ 2*r)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible r t ∧ cost (extendedWeights w) (extend r d) t ≤ K := by
  sorry

theorem affine_decision_iff [Fintype α] [DecidableEq α]
    {c s B : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (w d : α → α → ℝ) (hd : ∀ i, d i i = 0) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange 0 B u ∧ cost w d u ≤ K) ↔
      ∃ v, Ultrametric v ∧ InRange c (c+s*B) v ∧
        cost w (affine c s d) v ≤ s^2*K := by
  sorry

theorem normalized_decision_iff [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d)
    (hb : InRange 0 B d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible 3 t ∧
        cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t ≤ (1/B)^2*K := by
  sorry

theorem normalized_input_bounds [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d) :
    InRange 4 5 (affine 4 (1/B) d) ∧
      (∀ i j, i ≠ j → 3 < affine 4 (1/B) d i j) := by
  sorry

theorem normalized_strict_triangle [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d)
    (a b c : Option α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    extend 3 (affine 4 (1/B) d) a b <
      extend 3 (affine 4 (1/B) d) a c + extend 3 (affine 4 (1/B) d) c b := by
  sorry

theorem normalized_recovery [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d) (hb : InRange 0 B d)
    {t : Option α → Option α → ℝ} (ht : StarFeasible 3 t) :
    let u := recover 4 (1/B) (clipped 4 5 (restrict t))
    Ultrametric u ∧ InRange 0 B u ∧
      cost w d u ≤ B^2 * cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t := by
  sorry

end StarMSTChallenge
