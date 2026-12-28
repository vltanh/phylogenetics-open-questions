module
public import LocationMetric.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private lemma extend_tail {x : List α} {i : ℕ} (hi : i + 1 ≤ x.length) (r : ℕ) :
    (x.take (i+1)).drop (i+1-(r+1)) = (x.take i).drop (i-r) ++ [x[i]] := by
  rw [Nat.succ_sub_succ_eq_sub, List.take_succ_eq_append_getElem hi,
    List.drop_append_of_le_length (by
      rw [List.length_take_of_le (Nat.le_of_succ_le hi)]
      exact Nat.sub_le _ _)]

omit [DecidableEq α] in
private lemma matching_step {x y : List α} {i j : ℕ}
    (hi : i + 1 ≤ x.length) (hj : j + 1 ≤ y.length) (r : ℕ) :
    MatchingSuffix x y (i+1) (j+1) (r+1) ↔ x[i]? = y[j]? ∧ MatchingSuffix x y i j r := by
  rw [MatchingSuffix, MatchingSuffix, extend_tail hi, extend_tail hj,
    List.append_singleton_inj, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.some.injEq, Nat.succ_min_succ, Nat.succ_le_succ_iff]
  tauto

omit [DecidableEq α] in
private lemma matching_zero (x y : List α) (i j : ℕ) : MatchingSuffix x y i j 0 := by
  simp [MatchingSuffix, List.drop_eq_nil_of_le (List.length_take_le _ _)]

private lemma extend_slope (slope : ℝ≥0) (r : ℕ) :
    ((slope * ↑(r+1) : ℝ≥0) : ℝ≥0∞) = ((slope * r : ℝ≥0) : ℝ≥0∞) + (slope : ℝ≥0∞) := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ENNReal.coe_add]

theorem suffix_update (prices : Prices α) (spacing : Spacing) (x y : List α)
    (slope : ℝ≥0) (i j : ℕ) (hi : i + 1 ≤ x.length) (hj : j + 1 ≤ y.length) :
    suffixMinimum prices spacing x y slope (i + 1) (j + 1) =
      if x[i]? = y[j]? then
        min (editEnding prices spacing x y (i + 1) (j + 1))
          (suffixMinimum prices spacing x y slope i j + (slope : ℝ≥0∞))
      else editEnding prices spacing x y (i + 1) (j + 1) := by
  apply le_antisymm
  · have base : suffixMinimum prices spacing x y slope (i+1) (j+1) ≤
        editEnding prices spacing x y (i+1) (j+1) :=
      sInf_le ⟨0, matching_zero x y _ _, by simp⟩
    split
    next same =>
      refine le_min base ?_
      unfold suffixMinimum
      rw [ENNReal.sInf_add]
      apply le_iInf
      intro v
      apply le_iInf
      rintro ⟨r,hs,rfl⟩
      refine sInf_le ⟨r+1, (matching_step hi hj r).mpr ⟨same,hs⟩, ?_⟩
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, extend_slope, add_assoc]
    next => exact base
  · apply le_sInf
    rintro _ ⟨r,hs,rfl⟩
    cases r with
    | zero =>
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, ENNReal.coe_zero, add_zero]
      split
      · exact min_le_left _ _
      · exact le_rfl
    | succ r =>
      obtain ⟨same,h⟩ := (matching_step hi hj r).mp hs
      rw [ite_eq_left same, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
        extend_slope, ← add_assoc]
      refine (min_le_right _ _).trans (add_le_add_left ?_ _)
      exact sInf_le ⟨r,h,rfl⟩

theorem affine_inner_minimum (prices : Prices α) (x y : List α)
    (intercept slope : ℝ≥0) (i j : ℕ) :
    (sInf {weight : ℝ≥0∞ | ∃ r : ℕ, MatchingSuffix x y i j r ∧
      weight = editEnding prices (fun n => intercept + slope * n) x y (i - r) (j - r) +
        ((intercept + slope * r : ℝ≥0) : ℝ≥0∞)}) =
      (intercept : ℝ≥0∞) + suffixMinimum prices (fun n => intercept + slope * n) x y slope i j := by
  apply le_antisymm
  · rw [suffixMinimum, ENNReal.add_sInf]
    apply le_iInf
    intro v
    apply le_iInf
    rintro ⟨r,hs,rfl⟩
    refine sInf_le ⟨r,hs,?_⟩
    rw [ENNReal.coe_add]
    ac_rfl
  · apply le_sInf
    rintro _ ⟨r,hs,rfl⟩
    rw [ENNReal.coe_add, add_left_comm]
    refine add_le_add_right ?_ _
    exact sInf_le ⟨r,hs,rfl⟩

end LocationMetric
