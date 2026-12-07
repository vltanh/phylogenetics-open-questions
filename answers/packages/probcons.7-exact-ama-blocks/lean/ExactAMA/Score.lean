module

public import ExactAMA.Defs

@[expose] public section

set_option autoImplicit false

namespace ExactAMAChallenge

open scoped BigOperators Classical
open ExactAMA

private theorem nodup_of_nodup_rows {R : Type} (row : R → ℕ) (l : List R)
    (h : ∀ i, (l.filter (fun r => row r == i)).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      have hu := h (row x)
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.nodup_cons] at hu
      exact hu.1 (List.mem_filter.mpr ⟨hx, beq_self_eq_true _⟩)
    · apply ih
      intro i
      have hu := h i
      by_cases hi : row x = i
      · simp [hi] at hu
        exact hu.2
      · simpa [hi] using hu

private theorem shared_column_eq {R : Type} {a : Alignment R} (hn : a.flatten.Nodup)
    {c d : List R} {u : R} (hc : c ∈ a) (hd : d ∈ a) (hu : u ∈ c) (hu' : u ∈ d) :
    c = d := by
  induction a with
  | nil => cases hc
  | cons first rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp hc with he | hct
    · subst c
      rcases List.mem_cons.mp hd with he | hdt
      · exact he.symm
      · exact (hn.2.2 u hu u (List.mem_flatten.mpr ⟨d, hdt, hu'⟩) rfl).elim
    · rcases List.mem_cons.mp hd with he | hdt
      · subst d
        exact (hn.2.2 u hu' u (List.mem_flatten.mpr ⟨c, hct, hu⟩) rfl).elim
      · exact ih hn.2.1 hct hdt

private theorem partner_in_row_unique {R : Type} {row : R → ℕ} {input : ℕ → List R}
    {a : Alignment R} (ha : valid row input a) (hl : ∀ i, (input i).Nodup)
    {u v w : R} (h₁ : paired a u v) (h₂ : paired a u w) (hr : row v = row w) : v = w := by
  have hn : a.flatten.Nodup := nodup_of_nodup_rows row a.flatten
    (fun i => by
      change (rowOf row i a).Nodup
      rw [ha.1]
      exact hl i)
  obtain ⟨c, hc, hu, hv⟩ := h₁
  obtain ⟨d, hd, hu', hw⟩ := h₂
  have he := shared_column_eq hn hc hd hu hu'
  subst d
  have hcn : c.Nodup := hn.sublist (List.sublist_flatten_of_mem hc)
  exact (List.nodup_map_iff_inj_on hcn).mp (ha.2 c hc).2 v hv w hw hr

private theorem paired_symm {R : Type} {a : Alignment R} {u v : R}
    (h : paired a u v) : paired a v u := by
  obtain ⟨c, hc, hu, hv⟩ := h
  exact ⟨c, hc, hv, hu⟩

private theorem sum_partner_fibres {R : Type} [Fintype R]
    (row : R → ℕ) (rowCount : ℕ) (input : ℕ → List R) (a : Alignment R)
    (hrow : ∀ u, row u < rowCount) (hl : ∀ i, (input i).Nodup) (ha : valid row input a)
    (gap : R → ℕ → ℝ) (u : R) :
    (∑ j ∈ Finset.range rowCount,
      if row u ≠ j ∧ (∃ v, row v = j ∧ paired a u v) then gap u j else 0) =
      ∑ v : R, if row u ≠ row v ∧ paired a u v then gap u (row v) else 0 := by
  classical
  let f (v : R) := if row u ≠ row v ∧ paired a u v then gap u (row v) else 0
  rw [← Finset.sum_fiberwise_of_maps_to (g := row) (t := Finset.range rowCount)
    (fun v _ => Finset.mem_range.mpr (hrow v)) f]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : row u ≠ j ∧ ∃ v, row v = j ∧ paired a u v
  · obtain ⟨hne, v, hvrow, hvp⟩ := hj
    rw [Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨hne, v, hvrow, hvp⟩]
      simp [f, hvrow, hne, hvp]
    · intro w hw hne'
      have hwr : row w = j := (Finset.mem_filter.mp hw).2
      have hwp : ¬ paired a u w := fun h =>
        hne' (partner_in_row_unique ha hl h hvp (hwr.trans hvrow.symm))
      simp [f, hwp]
    · intro hv
      exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvrow⟩)).elim
  · simp only [ite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hvr : row v = j := (Finset.mem_filter.mp hv).2
    have hn : ¬(row u ≠ row v ∧ paired a u v) :=
      fun h => hj ⟨hvr ▸ h.1, v, hvr, h.2⟩
    exact ite_eq_right hn

private theorem split_matched_gap {R : Type} [Fintype R] (row : R → ℕ)
    (gap : R → ℕ → ℝ) (a : Alignment R) :
    (∑ u : R, ∑ v : R, if row u ≠ row v ∧ paired a u v then gap u (row v) else 0) =
      ∑ u : R, ∑ v : R,
        if row u < row v ∧ paired a u v then gap u (row v) + gap v (row u) else 0 := by
  classical
  let f (u v : R) := if row u < row v ∧ paired a u v then gap u (row v) else 0
  let g (u v : R) := if row u < row v ∧ paired a u v then gap v (row u) else 0
  calc
    _ = ∑ u : R, ∑ v : R, (f u v + g v u) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      have hp : paired a v u ↔ paired a u v := ⟨paired_symm, paired_symm⟩
      rcases lt_trichotomy (row u) (row v) with hlt | he | hgt
      · simp [f, g, hlt, hlt.ne, hlt.not_gt]
      · simp [f, g, he]
      · simp [f, g, hgt, hgt.ne', hgt.not_gt, hp]
    _ = (∑ u : R, ∑ v : R, f u v) + (∑ u : R, ∑ v : R, g u v) := by
      simp only [Finset.sum_add_distrib]
      exact congrArg ((∑ u : R, ∑ v : R, f u v) + ·)
        (Finset.sum_comm (f := fun u v => g v u))
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      dsimp [f, g]
      split <;> simp_all

/-- Each matched pair removes the two corresponding expected gap rewards. -/
theorem gap_baseline {R : Type} [Fintype R] (row : R → ℕ) (rowCount : ℕ)
    (input : ℕ → List R) (p : R → R → ℝ) (gap : R → ℕ → ℝ) (factor : ℝ)
    (a : Alignment R) (hrow : ∀ u, row u < rowCount)
    (hlabels : ∀ i, (input i).Nodup) (ha : valid row input a) :
    matchScore row p a + gapScore row rowCount gap factor a =
      allGap row rowCount gap factor + matchScore row (amaIncrement row p gap factor) a := by
  classical
  let removed := ∑ u : R, ∑ v : R,
    if row u < row v ∧ paired a u v then gap u (row v) + gap v (row u) else 0
  have hg : allGap row rowCount gap factor =
      gapScore row rowCount gap factor a + factor * removed := by
    unfold allGap gapScore
    rw [← mul_add]
    congr 1
    have hr :
        removed =
          ∑ u : R, ∑ j ∈ Finset.range rowCount,
            if row u ≠ j ∧ (∃ v, row v = j ∧ paired a u v) then gap u j else 0 := by
      dsimp only [removed]
      rw [← split_matched_gap row gap a]
      exact Finset.sum_congr rfl (fun u _ =>
        (sum_partner_fibres row rowCount input a hrow hlabels ha gap u).symm)
    rw [hr]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : row u ≠ j <;> by_cases hm : ∃ v, row v = j ∧ paired a u v <;> simp [hj, hm]
  have hscore : matchScore row (amaIncrement row p gap factor) a =
      matchScore row p a - factor * removed := by
    unfold matchScore
    dsimp [removed]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hp : row u < row v ∧ paired a u v <;> simp [hp, amaIncrement]
  rw [hg, hscore]
  ring

end ExactAMAChallenge
