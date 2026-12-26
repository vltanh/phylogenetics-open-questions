import GuardedInsertion.Defs

open scoped BigOperators
open GuardedInsertion

namespace GuardedInsertionChallenge

theorem jc_semigroup (r q : ℝ) (a b : Letter) :
    (∑ x : Letter, jc r a x * jc q x b) = jc (r * q) a b := by
  sorry

theorem insertion_factor (mass : Letter → ℝ) (letter : Letter) (q : ℝ)
    (hlikelihood : 0 < siteLikelihood mass) :
    (∑ a : Letter, mass a * jc q a letter) =
      siteLikelihood mass / 4 * (1 + q * coefficient mass letter) := by
  sorry

theorem conditional_gain {m : ℕ} (mass : Fin m → Letter → ℝ)
    (letters : Fin m → Letter) (q : ℝ) (hlikelihood : ∀ s, 0 < siteLikelihood (mass s)) :
    (∏ s, ∑ a : Letter, mass s a * jc q a (letters s)) =
      ((∏ s, siteLikelihood (mass s)) * uniformFactor m) *
        gain (fun s => coefficient (mass s) (letters s)) q := by
  sorry

theorem screen_bound {m : ℕ} (hm : 0 < m) (coefficients : Fin m → ℝ)
    (hrange : ∀ s, -1 ≤ coefficients s) {q cap : ℝ}
    (hq : 0 ≤ q) (hqcap : q ≤ cap) (hcap : cap < 1) :
    gain coefficients q ≤ gainBound coefficients cap := by
  sorry

theorem screen_same_winner {Split Pendant : Type} (score : Split × Pendant → ℝ)
    (bound : Split → ℝ) (initial : Split × Pendant) (splits : List (Split × List Pendant))
    (hbound : ∀ s p, score (s, p) ≤ bound s) :
    screenedScan score bound initial splits = fullScan score initial splits := by
  sorry

theorem positive_pendant_bound {m : ℕ} (coefficients : Fin m → ℝ)
    (hrange : ∀ s, -1 ≤ coefficients s) {g : ℝ} (hg : 0 ≤ g) (hg₁ : g < 1) :
    (1 - g) ^ m ≤ gain coefficients g := by
  sorry

theorem edge_optimizer (sites «matches» cap : ℝ)
    (hsites : 0 < sites) (hmatch₀ : 0 ≤ «matches») (hmatch₁ : «matches» ≤ sites)
    (hcap₀ : 0 ≤ cap) (hcap₁ : cap < 1) :
    let rStar := optimalTransmission sites «matches» cap
    0 ≤ rStar ∧ rStar ≤ cap ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ cap → edgeObjective sites «matches» r ≤ edgeObjective sites «matches» rStar := by
  sorry

theorem guarded_step (m : ℕ) (original preProposal inserted postProposal : ℝ)
    (hattach : uniformFactor m * guard original preProposal ≤ inserted) :
    original ≤ guard original preProposal ∧
      inserted ≤ guard inserted postProposal ∧
      uniformFactor m * guard original preProposal ≤ guard inserted postProposal ∧
      uniformFactor m * original ≤ guard inserted postProposal := by
  have guard_ge (incumbent candidate : ℝ) : incumbent ≤ guard incumbent candidate := by
    unfold GuardedInsertion.guard
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  have hpre := guard_ge original preProposal
  have hpost := guard_ge inserted postProposal
  have hfactor : 0 ≤ uniformFactor m := by
    unfold uniformFactor
    positivity
  exact ⟨hpre, hpost, hattach.trans hpost,
    (mul_le_mul_of_nonneg_left hpre hfactor).trans (hattach.trans hpost)⟩

end GuardedInsertionChallenge
