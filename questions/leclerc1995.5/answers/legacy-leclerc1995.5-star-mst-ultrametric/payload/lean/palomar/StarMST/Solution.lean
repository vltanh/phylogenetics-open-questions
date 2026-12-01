import StarMST.Main

/-! UNCOMPILED solution draft; definitions come from the library. -/

namespace StarMSTChallenge

open scoped BigOperators
open StarMST
variable {α : Type*}

theorem star_feasible_iff {r : ℝ} (hr : 0 ≤ r)
    (t : Option α → Option α → ℝ) :
    StarFeasible r t ↔
      Ultrametric (restrict t) ∧ InRange r (2*r) (restrict t) ∧
        t = extend r (restrict t) := by
  exact StarMST.star_feasible_iff hr t

theorem star_parent_lower_bound [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : StarCycle r u) (p : α → Option α) (hp : LoopFree p) :
    parentCost (extend r u) (fun _ => none) ≤ parentCost (extend r u) p := by
  exact StarMST.star_parent_lower_bound h p hp

theorem star_parent_strict [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : ∀ i j, i ≠ j → r < u i j) (p : α → Option α)
    (hp : LoopFree p) (hne : p ≠ fun _ => none) :
    parentCost (extend r u) (fun _ => none) < parentCost (extend r u) p := by
  exact StarMST.star_parent_strict h p hp hne

theorem exchange_improves [Fintype α] [DecidableEq α]
    {r : ℝ} {u : α → α → ℝ} {i j : α} (hij : i ≠ j) (h : u i j < r) :
    let p : α → Option α := fun k => if k = i then some j else none
    LoopFree p ∧ parentCost (extend r u) p < parentCost (extend r u) (fun _ => none) := by
  exact StarMST.exchange_improves hij h

theorem cost_extend [Fintype α] (r : ℝ) (w d u : α → α → ℝ) :
    cost (extendedWeights w) (extend r d) (extend r u) = cost w d u := by
  exact StarMST.cost_extend r w d u

theorem clip_correct [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d u : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (hu : Ultrametric u) :
    Ultrametric (clipped lo hi u) ∧ InRange lo hi (clipped lo hi u) ∧
      cost w d (clipped lo hi u) ≤ cost w d u := by
  exact StarMST.clip_correct hlo hord hw hd hdata hu

theorem affine_ultrametric [DecidableEq α] {c s B : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) {u : α → α → ℝ}
    (hu : Ultrametric u) (hb : InRange 0 B u) :
    Ultrametric (affine c s u) ∧ InRange c (c+s*B) (affine c s u) := by
  exact StarMST.affine_ultrametric hc hs hu hb

theorem cost_affine [Fintype α] [DecidableEq α] (c s : ℝ)
    (w d u : α → α → ℝ) (hd : ∀ i, d i i = 0) (hu : ∀ i, u i i = 0) :
    cost w (affine c s d) (affine c s u) = s^2 * cost w d u := by
  exact StarMST.cost_affine c s w d u hd hu

theorem recover_affine [DecidableEq α] (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (u : α → α → ℝ) (hu : ∀ i, u i i = 0) :
    recover c s (affine c s u) = u := by
  exact StarMST.recover_affine c hs u hu

theorem recover_correct [DecidableEq α] {c s B : ℝ} (hs : 0 < s)
    {v : α → α → ℝ} (hv : Ultrametric v) (hb : InRange c (c+s*B) v) :
    Ultrametric (recover c s v) ∧ InRange 0 B (recover c s v) ∧
      affine c s (recover c s v) = v := by
  exact StarMST.recover_correct hs hv hb

theorem clip_decision_iff [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K := by
  exact StarMST.clip_decision_iff hlo hord hw hd hdata K

theorem bounded_star_decision_iff [Fintype α] [DecidableEq α]
    {r lo hi : ℝ} (hr : 0 ≤ r) (hrlo : r ≤ lo) (hlohi : lo ≤ hi) (hhir : hi ≤ 2*r)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible r t ∧ cost (extendedWeights w) (extend r d) t ≤ K := by
  exact StarMST.bounded_star_decision_iff hr hrlo hlohi hhir hw hd hdata K

theorem affine_decision_iff [Fintype α] [DecidableEq α]
    {c s B : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (w d : α → α → ℝ) (hd : ∀ i, d i i = 0) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange 0 B u ∧ cost w d u ≤ K) ↔
      ∃ v, Ultrametric v ∧ InRange c (c+s*B) v ∧
        cost w (affine c s d) v ≤ s^2*K := by
  exact StarMST.affine_decision_iff hc hs w d hd K

theorem normalized_decision_iff [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d)
    (hb : InRange 0 B d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible 3 t ∧
        cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t ≤ (1/B)^2*K := by
  exact StarMST.normalized_decision_iff hB hw hd hb K

theorem normalized_input_bounds [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d) :
    InRange 4 5 (affine 4 (1/B) d) ∧
      (∀ i j, i ≠ j → 3 < affine 4 (1/B) d i j) := by
  exact StarMST.normalized_input_bounds hB hd hb

theorem normalized_strict_triangle [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d)
    (a b c : Option α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    extend 3 (affine 4 (1/B) d) a b <
      extend 3 (affine 4 (1/B) d) a c + extend 3 (affine 4 (1/B) d) c b := by
  exact StarMST.normalized_strict_triangle hB hd hb a b c hab hac hbc

theorem normalized_recovery [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d) (hb : InRange 0 B d)
    {t : Option α → Option α → ℝ} (ht : StarFeasible 3 t) :
    let u := recover 4 (1/B) (clipped 4 5 (restrict t))
    Ultrametric u ∧ InRange 0 B u ∧
      cost w d u ≤ B^2 * cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t := by
  exact StarMST.normalized_recovery hB hw hd hb ht

end StarMSTChallenge
