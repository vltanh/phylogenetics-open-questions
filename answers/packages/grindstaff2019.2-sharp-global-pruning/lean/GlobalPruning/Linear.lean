import GlobalPruning.Combinatorics

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

 theorem prune_sub (L : Finset α) (x y : Weight α) :
    prune L (x - y) = prune L x - prune L y := by
  ext t
  by_cases ht : t.Nonempty
  · simp only [prune, PiLp.toLp_apply, ht, if_true, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∩ L = t <;> simp [hs]
  · simp [prune, ht]

 theorem prune_on_support (L : Finset α) (v : Weight α)
    (S : Finset (Finset α)) (hS : ∀ s, s ∉ S → v s = 0) (t : Finset α) :
    prune L v t = if t.Nonempty then ∑ s ∈ fiber S L t, v s else 0 := by
  by_cases ht : t.Nonempty
  · simp only [prune, PiLp.toLp_apply, ht, if_true, fiber, Finset.sum_filter]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ hs
    simp [hS s hs]
  · simp [prune, ht]

/-- Cauchy--Schwarz on one edge-concatenation fiber. -/
 theorem fiber_sum_sq_le {S : Finset (Finset α)} (hS : Laminar S)
    (L t : Finset α) (ht : t.Nonempty) (v : Weight α) :
    (∑ s ∈ fiber S L t, v s) ^ 2 ≤
      (missing L + 1 : ℝ) * ∑ s ∈ fiber S L t, (v s) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fiber S L t)
    (fun _ => (1 : ℝ)) (fun s => v s)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hc : ((fiber S L t).card : ℝ) ≤ (missing L + 1 : ℝ) := by
    exact_mod_cast fiber_card_le hS L t ht
  exact hcs.trans (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg (fun s _ => sq_nonneg (v s))))

/-- No source coordinate is counted twice in the squared-energy bound. -/
 theorem fiber_energy (S : Finset (Finset α)) (L : Finset α) (v : Weight α) :
    (∑ t : Finset α, if t.Nonempty then
      ∑ s ∈ fiber S L t, (v s) ^ 2 else 0) =
      ∑ s ∈ S, if (s ∩ L).Nonempty then (v s) ^ 2 else 0 := by
  simp only [fiber, Finset.sum_filter]
  have hmove :
      (∑ t : Finset α, if t.Nonempty then
        ∑ s ∈ S, if s ∩ L = t then (v s) ^ 2 else 0 else 0) =
      ∑ t : Finset α, ∑ s ∈ S,
        if t.Nonempty then (if s ∩ L = t then (v s) ^ 2 else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.Nonempty <;> simp [ht]
  rw [hmove, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have he : (∑ t : Finset α,
      if t.Nonempty then (if s ∩ L = t then (v s) ^ 2 else 0) else 0) =
      ∑ t : Finset α, if t = s ∩ L then
        (if (s ∩ L).Nonempty then (v s) ^ 2 else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = s ∩ L
    · subst t
      simp
    · simp [ht, Ne.symm ht]
  rw [he]
  simp

/-- Exact orthant operator bound, with a proved combinatorial multiplicity. -/
 theorem prune_norm_le {S : Finset (Finset α)} (hS : Laminar S)
    (L : Finset α) (v : Weight α) (hv : ∀ s, s ∉ S → v s = 0) :
    ‖prune L v‖ ≤ Real.sqrt (missing L + 1) * ‖v‖ := by
  have hM : (0 : ℝ) ≤ missing L + 1 := by positivity
  have he : ‖prune L v‖ ^ 2 ≤ (missing L + 1 : ℝ) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ t : Finset α, (prune L v t) ^ 2
        ≤ ∑ t : Finset α, (missing L + 1 : ℝ) *
            (if t.Nonempty then ∑ s ∈ fiber S L t, (v s) ^ 2 else 0) := by
          apply Finset.sum_le_sum
          intro t _
          rw [prune_on_support L v S hv t]
          by_cases ht : t.Nonempty
          · simp only [ht, if_true]
            exact fiber_sum_sq_le hS L t ht v
          · simp [ht]
      _ = (missing L + 1 : ℝ) *
          ∑ s ∈ S, if (s ∩ L).Nonempty then (v s) ^ 2 else 0 := by
            rw [← Finset.mul_sum, fiber_energy]
      _ ≤ (missing L + 1 : ℝ) * ∑ s ∈ S, (v s) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hM
          apply Finset.sum_le_sum
          intro s _
          split_ifs
          · exact le_rfl
          · exact sq_nonneg (v s)
      _ ≤ (missing L + 1 : ℝ) * ∑ s : Finset α, (v s) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hM
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun s _ _ => sq_nonneg (v s))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow, Real.sq_sqrt hM] using he

 theorem prune_segment_le (L : Finset α) {x y : Weight α}
    (hxy : SameOrthant x y) :
    dist (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * dist x y := by
  rw [dist_eq_norm, ← prune_sub, dist_eq_norm]
  apply prune_norm_le hxy
  intro s hs
  have hx : x s = 0 := by
    by_contra h
    exact hs (Finset.mem_union_left _ ((mem_active _ _).mpr h))
  have hy : y s = 0 := by
    by_contra h
    exact hs (Finset.mem_union_right _ ((mem_active _ _).mpr h))
  simp [hx, hy]

end GlobalPruning
