module

public import HDPermutation.Defs

@[expose] public section

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

/-- Ties use a nonstrict tail; at most k observations have upper rank at most k. -/
theorem rank_card_bound {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (k : ℕ) : (rejectionSet score k).card ≤ k := by
  classical
  by_cases hn : (rejectionSet score k).Nonempty
  · obtain ⟨x, hx, hmin⟩ := (rejectionSet score k).exists_min_image score hn
    have hsub : rejectionSet score k ⊆
        Finset.univ.filter (fun y => score x ≤ score y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hmin y hy⟩
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hx).2
  · have hz : rejectionSet score k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hz]

theorem upperRank_positive {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (x : Ω) : 1 ≤ upperRank score x := by
  classical
  apply Finset.one_le_card.mpr
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩⟩

/-- Finite probability bookkeeping behind the standard exchangeable-rank test. -/
theorem sum_rejectionMass_bound {Ω I B : Type*} [Fintype Ω] [Fintype I]
    [LinearOrder B] (weight : Ω → ℝ) (score : Ω → I → B)
    (hw : ∀ ω, 0 ≤ weight ω) (k : ℕ) :
    (∑ i, rejectionMass weight score k i) ≤ (k : ℝ) * ∑ ω, weight ω := by
  classical
  unfold rejectionMass
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ i, if upperRank (score ω) i ≤ k then weight ω else 0) =
        ∑ ω, ((rejectionSet (score ω) k).card : ℝ) * weight ω := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [← Finset.sum_filter]
          simp [rejectionSet]
    _ ≤ ∑ ω, (k : ℝ) * weight ω := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rank_card_bound (score ω) k) (hw ω)
    _ = (k : ℝ) * ∑ ω, weight ω := by rw [Finset.mul_sum]

/-- Exchangeability makes the rejection mass independent of the selected index. -/
theorem exchangeable_rank_bound {Ω I B : Type*} [Fintype Ω] [Fintype I]
    [LinearOrder B] (weight : Ω → ℝ) (score : Ω → I → B)
    (hw : ∀ ω, 0 ≤ weight ω) (k : ℕ) (p : ℝ)
    (hsym : ∀ i, rejectionMass weight score k i = p) :
    (Fintype.card I : ℝ) * p ≤ (k : ℝ) * ∑ ω, weight ω := by
  have h := sum_rejectionMass_bound weight score hw k
  simpa only [hsym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- Independent site laws may differ by fixed, known ancestral/rate classes. -/
theorem stratified_likelihood_invariant {I C S : Type*} [Fintype I]
    (stratum : I → S) (law : S → C → ℝ) (word : I → C)
    (p : Equiv.Perm I) (hp : ∀ i, stratum (p i) = stratum i) :
    wordLikelihood stratum law (fun i => word (p i)) =
      wordLikelihood stratum law word := by
  unfold wordLikelihood
  calc
    (∏ i, law (stratum i) (word (p i))) =
        ∏ i, law (stratum (p i)) (word (p i)) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hp i]
    _ = ∏ i, law (stratum i) (word i) := Equiv.prod_comp p (fun i => law (stratum i) (word i))

end HDPermutation
