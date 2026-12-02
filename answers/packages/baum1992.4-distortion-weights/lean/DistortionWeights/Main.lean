module

public import DistortionWeights.Defs

/-! The manuscript's local pruning, overlap score, and optimization statements. -/

public section

open scoped BigOperators

namespace DistortionWeights

/-- Lemma 1, leaf deletion. The unobserved leaf contributes zero after minimizing its state. -/
theorem remove_free_leaf (a : Bool) : min (change a false) (change a true) = 0 := by
  cases a <;> decide

/-- Lemma 1, edge suppression. The minimum cost with a free middle state is the new edge cost. -/
theorem suppress_free_vertex (a b : Bool) :
    min (change a false + change false b) (change a true + change true b) = change a b := by
  cases a <;> cases b <;> decide

/-- Lemma 2, first part. Both observed states are present and all observations are at leaves. -/
theorem step_bounds {V : Type*} [Fintype V] (G : ScoredGraph V) (s : ℕ)
    (hConnected : IsConnected G) (hLeaves : ObservedAreLeaves G)
    (h0 : 0 < stateCount G false) (h1 : 0 < stateCount G true)
    (hMin : HasMinimum G s) :
    1 ≤ s ∧ s ≤ min (stateCount G false) (stateCount G true) := by
  sorry

/-- Lemma 2, loss in the unit interval for an informative comparison. -/
theorem normalized_loss (s g : ℝ) (hLow : 1 ≤ s) (hHigh : s ≤ g) (hInformative : 1 < g) :
    0 ≤ distortion s g ∧ distortion s g ≤ 1 := by
  unfold distortion
  have hDenom : 0 < g - 1 := sub_pos.mpr hInformative
  refine ⟨div_nonneg (sub_nonneg.mpr hLow) hDenom.le, ?_⟩
  apply (div_le_iff₀ hDenom).2
  linarith

/-- After Lemma 2. Empty comparison sets give one, and all weights satisfy the uniform bounds. -/
theorem weight_bounds {J : Type*} (θ : ℝ) (informative : Finset J) (loss : J → ℝ)
    (hθ : 0 ≤ θ ∧ θ < 1) (hLoss : ∀ j ∈ informative, 0 ≤ loss j ∧ loss j ≤ 1) :
    (1 - θ ≤ fixedWeight θ informative loss ∧ fixedWeight θ informative loss ≤ 1) ∧
    (informative = ∅ → fixedWeight θ informative loss = 1) := by
  sorry

/-- Theorem 3. The pointwise excess bounds, the minimizer bound, and agreement at zero. -/
theorem excess_bound {C T : Type*} [Fintype C] (candidate : T → Prop)
    (θ : ℝ) (w : C → ℝ) (h : T → C → ℝ) (tw tstar : T)
    (hθ : 0 ≤ θ ∧ θ < 1) (hw : ∀ c : C, 1 - θ ≤ w c ∧ w c ≤ 1)
    (hn : ∀ t : T, candidate t → ∀ c : C, 0 ≤ h t c)
    (htw : candidate tw) (htstar : candidate tstar)
    (hMinWeighted : ∀ t : T, candidate t → weightedExcess w (h tw) ≤ weightedExcess w (h t))
    (hMinEqual : ∀ t : T, candidate t → totalExcess (h tstar) ≤ totalExcess (h t)) :
    (∀ t : T, candidate t →
      (1 - θ) * totalExcess (h t) ≤ weightedExcess w (h t) ∧
      weightedExcess w (h t) ≤ totalExcess (h t)) ∧
    totalExcess (h tw) ≤ totalExcess (h tstar) / (1 - θ) ∧
    (∀ t : T, candidate t → (weightedExcess w (h t) = 0 ↔ totalExcess (h t) = 0)) := by
  sorry

end DistortionWeights
