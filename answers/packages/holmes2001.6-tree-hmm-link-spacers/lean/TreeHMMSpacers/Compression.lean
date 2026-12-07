module

public import TreeHMMSpacers.Defs

public section

open scoped InnerProductSpace

namespace TreeHMMSpacers

/-- Compression of a self-adjoint step to an orthogonally projected subspace. -/
theorem projection_compression {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P S : H →ₗ[ℝ] H)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (hIdem : ∀ x, P (P x) = P x) (f : H) (hf : P f = f) :
    ⟪f, P (S (S f)) - P (S (P (S f)))⟫_ℝ = ‖S f - P (S f)‖ ^ 2 := by
  let w := S f - P (S f)
  have hpw : P w = 0 := by simp only [w, map_sub, hIdem, sub_self]
  have hf' : S f = P (S f) + w := by simp [w]
  calc
    _ = ⟪f, P (S w)⟫_ℝ := by rw [show w = _ from rfl, map_sub, map_sub]
    _ = ⟪P f, S w⟫_ℝ := (hP f _).symm
    _ = ⟪S f, w⟫_ℝ := by rw [hf, hS]
    _ = ⟪P (S f), w⟫_ℝ + ⟪w, w⟫_ℝ := by
      nth_rw 1 [hf']
      exact inner_add_left _ _ _
    _ = ‖w‖ ^ 2 := by rw [hP, hpw, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]

/-- Hidden scaffold letters give a strict compression gap for a reversible switch. -/
theorem two_site_compression_gap :
    observedTransition twoSiteWord twoSiteStationary (compose twoSiteStep twoSiteStep) 1 1 -
      compose (observedTransition twoSiteWord twoSiteStationary twoSiteStep)
        (observedTransition twoSiteWord twoSiteStationary twoSiteStep) 1 1 = (1 / 32 : ℝ) := by
  norm_num [observedTransition, compose, pushforward, twoSiteWord, twoSiteStationary, twoSiteStep,
    tsum_fintype, Fintype.sum_prod_type, Fintype.univ_bool, Fin.sum_univ_succ]

end TreeHMMSpacers
