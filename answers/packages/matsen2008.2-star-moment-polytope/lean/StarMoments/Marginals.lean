module

public import StarMoments.WitnessDefs
public import StarMoments.CFN
public import StarMoments.FullStar

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

/-- `prop:five` The real density agrees with the rational mass table. -/
theorem quintet_mass (z : Site 5) :
    degreeTwoDensity 5 (2/5) z = (fiveMass z : ℝ) := by
  have he : degreeTwoDensity 5 (2/5) = fun y => (fiveMass y : ℝ) := by
    apply fourier_injective
    funext A
    rw [degree_two_fourier]
    have h := congrArg (Rat.castHom ℝ) (five_moments_exact A)
    unfold fiveMoment at h
    have hi (b : Bool) : (Rat.castHom ℝ) (sign b) = realSign b := by
      cases b <;> norm_num [realSign,sign]
    simp only [map_sum,map_mul,map_prod,hi,apply_ite (Rat.castHom ℝ)] at h
    simpa [fourier,character_as_product,flatProfile] using h.symm
  exact congrFun he z

/-- `thm:hidden` Actual positive laws witness the obstruction from five taxa onward. -/
theorem closed_obstruction {n : ℕ} (hn : 5 ≤ n) :
    (∀ z, 0 < obstruction n z) ∧ (∑ z, obstruction n z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n, closedCFN (marginal f (obstruction n))) ∧
    ¬ closedCFN (obstruction n) := by
  by_cases h : n = 5
  · subst n
    simp only [obstruction,ite_true]
    refine ⟨?_,degree_two_normalized _ _,?_,?_⟩
    · intro z
      rw [quintet_mass]
      exact_mod_cast five_mass_probability.1 z
    · intro k hk f
      have he : fourier (marginal f (degreeTwoDensity 5 (2/5))) =
          flatProfile (2/5) := by
        funext A
        rw [fourier_marginal,show fourier (degreeTwoDensity 5 (2/5)) = flatProfile (2/5) from
          funext (degree_two_fourier 5 _),restrict_flat]
      rw [closed_iff_star,he]
      by_cases hk' : 3 ≤ k
      · apply flat_star_of_threshold hk' _ (by norm_num)
        interval_cases k <;> norm_num [pairCount]
      · exact flat_small (by omega) _ (by norm_num) (by norm_num)
    · rw [closed_iff_star,show fourier (degreeTwoDensity 5 (2/5)) = flatProfile (2/5) from
          funext (degree_two_fourier 5 _)]
      exact quintet_full_not_star
  · obtain ⟨hp,ht,hm,hf⟩ := every_proper_marginal_obstruction (n := n) (by omega)
    simp only [obstruction,ite_eq_right h,closed_iff_star]
    exact ⟨hp,ht,hm,hf⟩

end StarMoments
