module

public import ParametricAlignments.Defs

public section

open scoped BigOperators
open ParametricAlignmentsChallenge

namespace ParametricAlignments

private theorem eval_average {d : ℕ} (cell : Cell d) (form : Form d) (point : Point d)
    (w : Fin cell.cornerCount → ℝ) (hsum : ∑ j, w j = 1)
    (hpoint : ∀ i, point i = ∑ j, w j * cell.corner j i) :
    eval form point = ∑ j, w j * eval form (cell.corner j) := by
  unfold eval
  simp_rw [hpoint, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hsum, one_mul, Finset.sum_comm (s := Finset.univ (α := Fin d))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem corner_mem_cell {d : ℕ} (c : Cell d) (j : Fin c.cornerCount) :
    inCell c (c.corner j) := by
  refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (if i = j then (1 : ℝ) else 0)
    split <;> norm_num
  · simp
  · intro i
    simp [ite_mul]

theorem certify_cell_from_corners {d : ℕ} (baseline : Set (Form d)) (cell : Cell d)
    (hSelected : cell.baseline ∈ baseline)
    (hVertices : ∀ j, ∀ other ∈ baseline, eval cell.baseline (cell.corner j) ≤ eval other (cell.corner j))
    (point : Point d) (hPoint : inCell cell point) :
    IsLeast { y | ∃ form ∈ baseline, eval form point = y } (eval cell.baseline point) := by
  obtain ⟨w, hw, hsum, hpoint⟩ := hPoint
  refine ⟨⟨cell.baseline, hSelected, rfl⟩, ?_⟩
  rintro _ ⟨other, hOther, rfl⟩
  rw [eval_average cell cell.baseline point w hsum hpoint, eval_average cell other point w hsum hpoint]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVertices j other hOther) (hw j)

theorem threshold_witness_for_path {d : ℕ} (domain : Set (Point d)) (opt : Point d → ℝ)
    (cells : List (Cell d)) (hDiagram : certified domain opt cells)
    (form slack : Form d) (multiplier : ℝ) :
    (∃ θ ∈ domain, eval form θ ≤ limit opt multiplier slack θ) ↔
      (∃ v, witness cells v ∧ eval form v ≤ limit opt multiplier slack v) := by
  constructor
  · rintro ⟨θ, hθ, hqual⟩
    obtain ⟨cell, hcell, hm⟩ := hDiagram.1 θ hθ
    obtain ⟨w, hw, hsum, hcoords⟩ := hm
    have hOpt (x : Point d) (hx : inCell cell x) :
        limit opt multiplier slack x = multiplier * eval cell.baseline x + eval slack x := by
      unfold limit
      rw [hDiagram.2.2 cell hcell x hx]
    by_contra! hnone
    have hj (j : Fin cell.cornerCount) :
        multiplier * eval cell.baseline (cell.corner j) + eval slack (cell.corner j) <
          eval form (cell.corner j) := by
      rw [← hOpt _ (corner_mem_cell cell j)]
      exact hnone _ ⟨cell, hcell, j, rfl⟩
    have hpos : ∃ j, 0 < w j := by
      by_contra! h
      have hzero := Finset.sum_eq_zero (s := Finset.univ)
        (f := w) fun j _ => le_antisymm (h j) (hw j)
      linarith
    obtain ⟨j, hjpos⟩ := hpos
    have hlt : (∑ i, w i *
        (multiplier * eval cell.baseline (cell.corner i) + eval slack (cell.corner i))) <
          ∑ i, w i * eval form (cell.corner i) :=
      Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hj i).le (hw i))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hj j) hjpos⟩
    have havg :
        (∑ i, w i * (multiplier * eval cell.baseline (cell.corner i) +
            eval slack (cell.corner i))) =
            multiplier * eval cell.baseline θ + eval slack θ := by
      rw [eval_average cell cell.baseline θ w hsum hcoords, eval_average cell slack θ w hsum hcoords]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [havg, ← eval_average cell form θ w hsum hcoords, ← hOpt θ ⟨w, hw, hsum, hcoords⟩] at hlt
    exact (not_lt_of_ge hqual hlt)
  · rintro ⟨v, hv, hqual⟩
    exact ⟨v, hDiagram.2.1 v hv, hqual⟩

theorem exact_validity_region {d : ℕ} (domain : Set (Point d)) (opt : Point d → ℝ)
    (baseline : Set (Form d)) (hForms : isEnvelope domain opt baseline)
    (form slack : Form d) (multiplier : ℝ) (hMultiplier : 0 ≤ multiplier)
    (point : Point d) (hPoint : point ∈ domain) :
    eval form point ≤ limit opt multiplier slack point ↔
      ∀ p ∈ baseline, eval form point - multiplier * eval p point - eval slack point ≤ 0 := by
  have hf := hForms point hPoint
  constructor
  · intro h p hp
    unfold limit at h
    have hb := mul_le_mul_of_nonneg_left (hf.2 ⟨p, hp, rfl⟩) hMultiplier
    linarith
  · intro h
    obtain ⟨p, hp, he⟩ := hf.1
    have hh := h p hp
    unfold limit
    rw [← he]
    linarith

end ParametricAlignments
