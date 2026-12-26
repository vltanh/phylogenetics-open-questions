import LocalBioNJ.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJ

private theorem six_geometry : PositiveBinary sixTree := by
  unfold PositiveBinary
  have card : sixTree.splits.card = 3 := by decide
  have sizes : ∀ S ∈ sixTree.splits, 2 ≤ S.card ∧ 2 ≤ (Finset.univ \ S).card := by decide
  have compatible : ∀ S ∈ sixTree.splits, ∀ U ∈ sixTree.splits,
      Compatible S U ∧ U ≠ Finset.univ \ S := by
    have : ∀ S ∈ sixTree.splits, ∀ U ∈ sixTree.splits,
        (Disjoint S U ∨ S ⊆ U ∨ U ⊆ S ∨ S ∪ U = Finset.univ) ∧ U ≠ Finset.univ \ S := by decide
    exact this
  refine ⟨card, ?_, ?_, compatible⟩
  · intro a; norm_num [sixTree]
  · intro S hS
    exact ⟨(sizes S hS).1, (sizes S hS).2, by change (0 : ℝ) < (if (2 : Fin 6) ∈ S then 1 else 3); split_ifs <;> norm_num⟩

private def intLength (S : Finset (Fin 6)) : ℤ := if 2 ∈ S then 1 else 3

private def intCut (S : Finset (Fin 6)) (a b : Fin 6) : ℤ :=
  if (a ∈ S ↔ b ∈ S) then 0 else intLength S

private def intDistance (a b : Fin 6) : ℤ :=
  if a = b then 0 else 2 + ∑ S ∈ sixTree.splits, intCut S a b

private def intScore (a b : Fin 6) : ℤ :=
  4 * intDistance a b - (∑ k : Fin 6, intDistance a k) - (∑ k : Fin 6, intDistance b k)

private theorem cast_score (a b : Fin 6) : (intScore a b : ℝ) = q sixTree.distance Finset.univ a b := by
  have cut (S : Finset (Fin 6)) (i j : Fin 6) : (intCut S i j : ℝ) = cutDistance S (sixTree.length S) i j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases h : (2 : Fin 6) ∈ S <;>
      simp [intCut, intLength, cutDistance, sixTree, hi, hj, h]
  have distance (i j : Fin 6) : (intDistance i j : ℝ) = sixTree.distance i j := by
    by_cases h : i = j
    · simp [intDistance, WeightedSplits.distance, h]
    · simp only [intDistance, WeightedSplits.distance, ite_eq_right h, Int.cast_add, Int.cast_ofNat,
        Int.cast_sum, cut]
      norm_num [sixTree]
  norm_num [intScore, q, distance]

private theorem six_strict (a b : Fin 6) (ha : b ≠ a) (hb : b ≠ sixRow a) :
    q sixTree.distance Finset.univ a (sixRow a) < q sixTree.distance Finset.univ a b := by
  have checked : ∀ (i j : Fin 6), j ≠ i → j ≠ sixRow i → intScore i (sixRow i) < intScore i j := by decide
  rw [← cast_score, ← cast_score]
  exact_mod_cast checked a b ha hb

private theorem six_reverses (a : Fin 6) : sixRow (sixRow a) = a := by decide +revert

private theorem six_moves (a : Fin 6) : sixRow a ≠ a := by decide +revert

private theorem six_noncherry : ¬ CherryIn sixTree Finset.univ 2 3 := by
  intro ch
  let S : Finset (Fin 6) := {0, 1, 2}
  have inc : S ∈ sixTree.splits := by decide
  have left : 2 ≤ (Finset.univ ∩ S).card := by decide
  have right : 2 ≤ (Finset.univ \ S).card := by decide
  exact (by decide : (3 : Fin 6) ∉ S) ((ch S inc left right).mp (by decide))

private theorem six_other_cherry (a : Fin 6) (ha : a ∉ ({2, 3} : Finset (Fin 6))) :
    CherryIn sixTree Finset.univ a (sixRow a) := by
  have verified : ∀ (a : Fin 6), a ∉ ({2, 3} : Finset (Fin 6)) →
      ∀ S ∈ sixTree.splits, a ∈ S ↔ sixRow a ∈ S := by decide
  exact fun S hS _ _ => verified a ha S hS

private theorem involution_orbit {n : ℕ} (f : Fin n → Fin n) (invol : ∀ a, f (f a) = a)
    (a : Fin n) (k : ℕ) : (f^[k]) a = a ∨ (f^[k]) a = f a := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · exact Or.inr (congrArg f h)
    · exact Or.inl ((congrArg f h).trans (invol a))

private theorem six_bad_starts : BadStarts sixTree sixRow = ({2, 3} : Finset (Fin 6)) := by
  classical
  ext a
  simp only [BadStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, _, reaches, bad⟩
    obtain ⟨hi, hj, k, reached⟩ := reaches
    by_contra ha
    have cherry := six_other_cherry a ha
    have reversed : CherryIn sixTree Finset.univ (sixRow a) a :=
      fun S hS hl hr => (cherry S hS hl hr).symm
    rcases reached with h | h
    · rcases involution_orbit sixRow six_reverses a k with atA | atSibling
      · have ia := h.symm.trans atA
        have jb := hi.symm.trans (congrArg sixRow ia)
        exact (by simpa only [ia, jb] using bad : ¬ CherryIn sixTree Finset.univ a (sixRow a)) cherry
      · have ia := h.symm.trans atSibling
        have jb := hi.symm.trans ((congrArg sixRow ia).trans (six_reverses a))
        exact (by simpa only [ia, jb] using bad : ¬ CherryIn sixTree Finset.univ (sixRow a) a) reversed
    · rcases involution_orbit sixRow six_reverses a k with atA | atSibling
      · have ja := h.symm.trans atA
        have ib := hj.symm.trans (congrArg sixRow ja)
        exact (by simpa only [ja, ib] using bad : ¬ CherryIn sixTree Finset.univ (sixRow a) a) reversed
      · have ja := h.symm.trans atSibling
        have ib := hj.symm.trans ((congrArg sixRow ja).trans (six_reverses a))
        exact (by simpa only [ja, ib] using bad : ¬ CherryIn sixTree Finset.univ a (sixRow a)) cherry
  · intro ha
    have start : (sixRow^[0]) a = 2 ∨ (sixRow^[0]) a = 3 := by
      simpa using ha
    exact ⟨2, 3, by decide, ⟨by decide, by decide, 0, start⟩, six_noncherry⟩

/-- On an explicit six-leaf metric the reciprocal selector has two false starting leaves. -/
theorem six_leaf_false_basin (rank : Fin 6 → Fin 6 → ℕ) :
    PositiveBinary sixTree ∧
    RowNext (q sixTree.distance Finset.univ) rank (fun _ _ => True) sixRow ∧
    ReachesPair sixRow 2 2 3 ∧ ReachesPair sixRow 3 2 3 ∧
    ¬ CherryIn sixTree Finset.univ 2 3 ∧
    BadStarts sixTree sixRow = ({2, 3} : Finset (Fin 6)) := by
  refine ⟨six_geometry, ?_, ?_, ?_, six_noncherry, six_bad_starts⟩
  · intro a _
    exact ⟨six_moves a, trivial, fun b ha hb _ => Or.inl (six_strict a b ha hb)⟩
  · exact ⟨by decide, by decide, 0, Or.inl rfl⟩
  · exact ⟨by decide, by decide, 0, Or.inr rfl⟩

end LocalBioNJ
