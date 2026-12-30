module

public import LocusQuartets.RootBirthCancel

@[expose] public noncomputable section

namespace LocusQuartets.Root

namespace Birth

open scoped Classical

variable {m S : ℕ} {s : Split} {t : Tree}

theorem gap_lower (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (ht : t.On m) (agg : Bool) (s : Split) :
    (if admits s t then maternalGap S agg s t else 0) ≤ outcome (birth S) agg .xy s id t := by
  rw [outcome,id_eq]
  by_cases hne : s = .xy
  · subst s
    simp [admits]
  split
  · rw [maternalGap,maternal_eq hm ht hx hy (.inl hne) agg]
    apply sub_le_sub_right
    exact_mod_cast maternal_le (S := S) hm ht agg .xy
  next hf =>
    have h : ¬ ((Free 1 2 t ∨ Free 0 3 t) ∧ (Free 1 3 t ∨ Free 0 2 t)) := by
      intro h'
      cases s
      · exact hne rfl
      · exact hf h'.1
      · exact hf h'.2
    rw [score_vanish ht hx hy (.inl hne) agg h,Nat.cast_zero,sub_zero]
    exact Nat.cast_nonneg _

theorem gap_sum (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (agg : Bool) (s : Split) :
    0 ≤ weighted m (initial m) (outcome (birth S) agg .xy s id) := by
  rw [← maternal_cancel hm S agg s,weighted,weighted]
  apply Finset.sum_le_sum
  intro t ht
  have ht' := shapes_iff.mp (List.mem_toFinset.mp ht)
  exact mul_le_mul_of_nonneg_left (gap_lower hm hx hy ht' agg s) (Nat.cast_nonneg _)

theorem gap_exact (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (he : 2 ∈ lineages S ∨ 3 ∈ lineages S)
    (ht : t.On m) (agg : Bool) (s : Split) :
    (if admits s t then maternalGap S agg s t else 0) = outcome (birth S) agg .xy s id t := by
  rw [outcome,id_eq]
  by_cases hne : s = .xy
  · subst s
    simp [admits]
  split
  · rw [maternalGap,maternal_eq hm ht hx hy (.inr he) agg,maternal_eq hm ht hx hy (.inr he) agg]
  next hf =>
    have h : ¬ ((Free 1 2 t ∨ Free 0 3 t) ∧ (Free 1 3 t ∨ Free 0 2 t)) := by
      intro h'
      cases s
      · exact hne rfl
      · exact hf h'.1
      · exact hf h'.2
    rw [score_vanish ht hx hy (.inr he) agg h,score_vanish ht hx hy (.inr he) agg h,sub_self]

theorem gap_sum_zero (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (he : 2 ∈ lineages S ∨ 3 ∈ lineages S) (agg : Bool) (s : Split) :
    weighted m (initial m) (outcome (birth S) agg .xy s id) = 0 := by
  rw [← maternal_cancel hm S agg s,weighted,weighted]
  apply Finset.sum_congr rfl
  intro t ht
  rw [gap_exact hm hx hy he (shapes_iff.mp (List.mem_toFinset.mp ht))]

end Birth

/-- A single ancestral birth with both x and y below the birth has
nonnegative expected root contrast against either alternative split.
Mothers not selected for the quartet may occur in arbitrarily many
additional slots. The calculation ends at the entering daughter. -/
theorem birth_nonneg {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (agg : Bool) (s : Split) :
    0 ≤ rootTest (birth S) m agg .xy s id := by
  rw [rootTest_pairEval _ _ _ _ _ _ (Birth.positive hm),pairEval_initial _ _ (Birth.positive hm),
    ← weighted_initial]
  exact div_nonneg (Birth.gap_sum hm hx hy agg s) (Nat.cast_nonneg _)

/-- If a third or fourth mark lies below the duplication, every
above-root comparison is tied in expectation. -/
theorem birth_zero {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (he : 2 ∈ lineages S ∨ 3 ∈ lineages S)
    (agg : Bool) (s : Split) : rootTest (birth S) m agg .xy s id = 0 := by
  rw [rootTest_pairEval _ _ _ _ _ _ (Birth.positive hm),pairEval_initial _ _ (Birth.positive hm),
    ← weighted_initial,Birth.gap_sum_zero hm hx hy he,zero_div]

end LocusQuartets.Root
