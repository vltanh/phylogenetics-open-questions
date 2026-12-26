module
public import LocationMetric.Prefix
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
variable {α : Type} [DecidableEq α]

namespace PrefixDP

lemma ready_bound (prices : Prices α) (spacing : Spacing) {x y : List α} {i j : ℕ}
    (hi : i ≤ x.length) (hj : j ≤ y.length) {pre : List (Column α)} (h : Ready x y i j pre) :
    editEnding prices spacing x y i j ≤ (cost prices spacing pre : ℝ≥0∞) := by
  unfold editEnding
  split
  · exact bot_le
  next nonzero =>
    obtain ⟨align,rfl | last⟩ := h
    · have a := congrArg List.length align.1
      have b := congrArg List.length align.2.1
      rw [List.length_take_of_le hi] at a
      rw [List.length_take_of_le hj] at b
      exact False.elim (nonzero ⟨a.symm,b.symm⟩)
    · exact sInf_le ⟨pre,align,last,rfl⟩

lemma le_ready_add {prices : Prices α} {spacing : Spacing} {x y : List α} {i j : ℕ}
    {w b : ℝ≥0∞} (h : ∀ pre, Ready x y i j pre → w ≤ (cost prices spacing pre : ℝ≥0∞) + b) :
    w ≤ editEnding prices spacing x y i j + b := by
  unfold editEnding
  split
  next zero =>
    obtain ⟨rfl,rfl⟩ := zero
    simpa [cost, costFrom] using h [] (by simp [Ready, IsAlignment])
  next =>
    rw [ENNReal.sInf_add]
    apply le_iInf
    intro a
    apply le_iInf
    rintro ⟨pre,ha,he,rfl⟩
    exact h pre ⟨ha,Or.inr he⟩

end PrefixDP

open PrefixDP

theorem edit_recurrence (prices : Prices α) (spacing : Spacing)
    (x y : List α) (i j : ℕ) (hi : i ≤ x.length) (hj : j ≤ y.length)
    (hstart : (i, j) ≠ (0, 0)) :
    editEnding prices spacing x y i j =
      sInf {weight | ∃ (p q r : ℕ) (a b : Option α),
        EditEdge x y p q i j a b ∧ MatchingSuffix x y p q r ∧
        weight = (prices a b : ℝ≥0∞) +
          editEnding prices spacing x y (p - r) (q - r) + (spacing r : ℝ≥0∞)} := by
  rw [editEnding, ite_eq_right (show ¬ (i = 0 ∧ j = 0) by
    rintro ⟨rfl,rfl⟩
    exact hstart rfl)]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨p,q,r,a,b,edge,hs,rfl⟩
    rw [add_comm (prices a b : ℝ≥0∞), add_assoc]
    apply le_ready_add
    intro pre hpre
    have he := add_edit edge (add_run hs hpre)
    have hp := (cons_before edge.1).trans hi
    have len := tail_length hp (le_min_iff.mp hs.1).1
    refine sInf_le ⟨_,he,⟨_,(a,b),rfl,edge.2.2⟩,?_⟩
    rw [charged_run prices spacing _ _ _ edge.2.2 hpre.2, len]
    show (cost prices spacing pre : ℝ≥0∞) + (prices a b + (spacing r : ℝ≥0∞)) =
      prices a b + (cost prices spacing pre : ℝ≥0∞) + spacing r
    ac_rfl
  · apply le_sInf
    rintro _ ⟨_,ha,⟨cs,c,rfl,ne⟩,rfl⟩
    obtain ⟨p,q,edge,hcs⟩ := remove_edit hi hj ne ha
    have hp := (cons_before edge.1).trans hi
    have hq := (cons_before edge.2.1).trans hj
    obtain ⟨r,pre,hs,hpre,rfl⟩ := remove_run hp hq hcs
    have le := ready_bound prices spacing
      ((Nat.sub_le p r).trans hp) ((Nat.sub_le q r).trans hq) hpre
    rw [charged_run prices spacing _ _ _ ne hpre.2, tail_length hp (le_min_iff.mp hs.1).1]
    exact le_trans (sInf_le ⟨p,q,r,c.1,c.2,edge,hs,rfl⟩)
      (add_le_add_left (add_le_add_right le _) _)

theorem terminal_recurrence (prices : Prices α) (spacing : Spacing) (x y : List α) :
    distance prices spacing x y =
      sInf {weight | ∃ r : ℕ, MatchingSuffix x y x.length y.length r ∧
        weight = editEnding prices spacing x y (x.length - r) (y.length - r)} := by
  unfold distance
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨r,hs,rfl⟩
    rw [← add_zero (editEnding _ _ _ _ _ _)]
    apply le_ready_add
    intro pre hpre
    have ha := add_run hs hpre
    rw [List.take_length, List.take_length] at ha
    refine sInf_le ⟨_,ha,?_⟩
    rw [free_run prices spacing _ _ hpre.2, add_zero]
  · apply le_sInf
    rintro _ ⟨cs,ha,rfl⟩
    have ha' : IsAlignment (x.take x.length) (y.take y.length) cs := by simpa
    obtain ⟨r,pre,hs,hpre,rfl⟩ := remove_run le_rfl le_rfl ha'
    rw [free_run prices spacing _ _ hpre.2]
    exact le_trans (sInf_le ⟨r,hs,rfl⟩)
      (ready_bound prices spacing (Nat.sub_le _ _) (Nat.sub_le _ _) hpre)

end LocationMetric
