import ForestPrior.Defs

namespace ForestPrior

/-- The dynamic program counts its actual finite completion histories. -/
theorem history_cardinality (rs : List Bool) (b : ℕ) :
    Fintype.card (History rs b) = completionCount rs b := by
  induction rs generalizing b with
  | nil => change Fintype.card Unit = 1; exact Fintype.card_unique
  | cons r rs ih =>
    change Fintype.card
      ((Fin (oldChoices r b) × History rs b) ⊕ History rs (b + 1)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ih b, ih (b + 1)]
    rfl

theorem completion_count_positive (rs : List Bool) (b : ℕ) :
    0 < completionCount rs b := by
  induction rs generalizing b with
  | nil => simp [completionCount]
  | cons r rs ih =>
    have h := ih (b + 1)
    simp only [completionCount]
    omega

theorem unrank_rank_completion (rs : List Bool) (b : ℕ) (h : History rs b) :
    unrankCompletion rs b (rankCompletion rs b h) = h :=
  (completionRankEquiv rs b).symm_apply_apply h

theorem rank_unrank_completion (rs : List Bool) (b : ℕ)
    (i : Fin (completionCount rs b)) :
    rankCompletion rs b (unrankCompletion rs b i) = i :=
  (completionRankEquiv rs b).apply_symm_apply i

theorem unrank_completion_bijective (rs : List Bool) (b : ℕ) :
    Function.Bijective (unrankCompletion rs b) :=
  (completionRankEquiv rs b).symm.bijective

/-- The explicit ranking formula for each existing-color interval. -/
theorem rank_old_interval (r : Bool) (rs : List Bool) (b : ℕ)
    (c : Fin (oldChoices r b)) (h : History rs b) :
    (rankCompletion (r :: rs) b (Sum.inl (c, h))).val =
      (rankCompletion rs b h).val + completionCount rs b * c.val := rfl

/-- The new-color interval starts immediately after all existing-color intervals. -/
theorem rank_new_interval (r : Bool) (rs : List Bool) (b : ℕ)
    (h : History rs (b + 1)) :
    (rankCompletion (r :: rs) b (Sum.inr h)).val =
      oldChoices r b * completionCount rs b +
        (rankCompletion rs (b + 1) h).val := rfl

/-- The transition probabilities normalize at each dynamic-program state. -/
theorem completion_transition_normalized (r : Bool) (rs : List Bool) (b : ℕ) :
    (oldChoices r b : ℝ) *
        ((completionCount rs b : ℝ) / (completionCount (r :: rs) b : ℝ)) +
      (completionCount rs (b + 1) : ℝ) /
        (completionCount (r :: rs) b : ℝ) = 1 := by
  have hc : (completionCount (r :: rs) b : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (completion_count_positive (r :: rs) b))
  have hrec : (completionCount (r :: rs) b : ℝ) =
      (oldChoices r b : ℝ) * (completionCount rs b : ℝ) +
        (completionCount rs (b + 1) : ℝ) := by
    simp [completionCount]
  field_simp [hc]
  exact hrec.symm

/-- Telescoping of the actual recursive sampler: every completion has equal
probability.  This is a finite exact sampler, with no mixing hypothesis. -/
theorem sequential_mass_uniform (rs : List Bool) (b : ℕ) (h : History rs b) :
    sequentialMass rs b h = 1 / (completionCount rs b : ℝ) := by
  induction rs generalizing b with
  | nil => simp [sequentialMass, completionCount]
  | cons r rs ih =>
    have hc : (completionCount (r :: rs) b : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (completion_count_positive (r :: rs) b))
    cases h with
    | inl choice =>
      have hn : (completionCount rs b : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (completion_count_positive rs b))
      simp only [sequentialMass, ih b choice.2]
      field_simp [hc, hn]
    | inr next =>
      have hn : (completionCount rs (b + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (completion_count_positive rs (b + 1)))
      simp only [sequentialMass, ih (b + 1) next]
      field_simp [hc, hn]

theorem sequential_mass_nonnegative (rs : List Bool) (b : ℕ)
    (h : History rs b) : 0 ≤ sequentialMass rs b h := by
  rw [sequential_mass_uniform]
  positivity

theorem sequential_mass_normalized (rs : List Bool) (b : ℕ) :
    ∑ h : History rs b, sequentialMass rs b h = 1 := by
  classical
  have hc : (completionCount rs b : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (completion_count_positive rs b))
  simp_rw [sequential_mass_uniform]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, history_cardinality]
  field_simp [hc]

/-- Shifting the number of existing blocks converts the nonroot recurrence
into the ordinary restricted-growth recurrence for set partitions. -/
theorem tree_completion_shift (k b : ℕ) :
    completionCount (List.replicate k false) (b + 1) =
      completionCount (List.replicate k true) b := by
  induction k generalizing b with
  | zero => simp [completionCount]
  | succ k ih =>
    simp only [List.replicate_succ, completionCount, oldChoices]
    simp only [Bool.false_eq_true, if_false, if_true, Nat.add_sub_cancel]
    rw [ih b, ih (b + 1)]

/-- For a tree, its first root is forced into a new block.  The remaining
proper-partition history count equals the ordinary partition history count
on one fewer vertex. -/
theorem tree_completion_count (k : ℕ) :
    completionCount (true :: List.replicate k false) 0 =
      completionCount (List.replicate k true) 0 := by
  simpa [completionCount, oldChoices] using tree_completion_shift k 0

end ForestPrior
