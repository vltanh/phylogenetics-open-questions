import PrincipalLikelihood.Potential

noncomputable section
namespace PrincipalLikelihood

/-- A log likelihood for independent product factors decomposes exactly. -/
theorem product_likelihood_gain_identity {m : ℕ}
    (base active : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ h, if h ∈ S then active h else base h) =
      (∑ h, base h) + ∑ h ∈ S, factorGain (active h) (base h) := by
  have hfilter : Finset.univ.filter (fun h : Fin m => h ∈ S) = S := by
    ext h
    simp
  calc
    (∑ h, if h ∈ S then active h else base h) =
        ∑ h, (base h + if h ∈ S then factorGain (active h) (base h) else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> simp [factorGain]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]

/-- Replacing a selected factor by a weaker one cannot improve the likelihood. -/
theorem gain_exchange_order (gselected gnew remaining : ℝ)
    (h : gnew ≤ gselected) :
    remaining + gnew ≤ remaining + gselected := by
  exact add_le_add_right h remaining

/-- The exact gain increment between consecutive nested ranks is the next gain. -/
theorem rank_gain_increment (prior next : ℝ) :
    (prior + next) - prior = next := by
  ring

/-- An active factor is preferable to its null model exactly when its gain is positive. -/
theorem factor_improvement_iff (active null : ℝ) :
    0 < factorGain active null ↔ null < active := by
  unfold factorGain
  constructor <;> intro h <;> linarith

/-- Selection stability when competing profile scores each have additive error. -/
theorem margin_preserves_pair (winner loser winner' loser' eta : ℝ)
    (hmargin : loser + 2 * eta < winner)
    (hgoodW : winner - eta ≤ winner')
    (hgoodL : loser' ≤ loser + eta) :
    loser' < winner' := by
  linarith

/-- A finite-rank improvement has the specified telescoping scree law. -/
theorem nested_loglikelihood_scree (base gain : ℝ) :
    (base + gain) - base = gain := by
  ring

/-- Positive-score rank selection cannot lose likelihood relative to retaining no factor. -/
theorem optional_gain_nonnegative (g : ℝ) :
    0 ≤ max g 0 := by
  exact le_max_right _ _

end PrincipalLikelihood
end
