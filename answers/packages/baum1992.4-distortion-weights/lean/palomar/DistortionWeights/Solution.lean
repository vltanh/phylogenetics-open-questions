module

public import DistortionWeights.Main

/-! Compared statements forwarding to the draft library. -/

public section

open scoped BigOperators

namespace DistortionWeightsChallenge

open DistortionWeights

theorem remove_free_leaf (a : Bool) : min (change a false) (change a true) = 0 := by
  exact DistortionWeights.remove_free_leaf a

theorem suppress_free_vertex (a b : Bool) :
    min (change a false + change false b) (change a true + change true b) = change a b := by
  exact DistortionWeights.suppress_free_vertex a b

theorem step_bounds {V : Type*} [Fintype V] (G : ScoredGraph V) (s : ℕ)
    (hConnected : IsConnected G) (hLeaves : ObservedAreLeaves G)
    (h0 : 0 < stateCount G false) (h1 : 0 < stateCount G true)
    (hMin : HasMinimum G s) :
    1 ≤ s ∧ s ≤ min (stateCount G false) (stateCount G true) := by
  exact DistortionWeights.step_bounds G s hConnected hLeaves h0 h1 hMin

theorem normalized_loss (s g : ℝ) (hLow : 1 ≤ s) (hHigh : s ≤ g) (hInformative : 1 < g) :
    0 ≤ distortion s g ∧ distortion s g ≤ 1 := by
  exact DistortionWeights.normalized_loss s g hLow hHigh hInformative

theorem weight_bounds {J : Type*} (θ : ℝ) (informative : Finset J) (loss : J → ℝ)
    (hθ : 0 ≤ θ ∧ θ < 1) (hLoss : ∀ j ∈ informative, 0 ≤ loss j ∧ loss j ≤ 1) :
    (1 - θ ≤ fixedWeight θ informative loss ∧ fixedWeight θ informative loss ≤ 1) ∧
    (informative = ∅ → fixedWeight θ informative loss = 1) := by
  exact DistortionWeights.weight_bounds θ informative loss hθ hLoss

theorem excess_bound {C T : Type*} [Fintype C] (candidate : T → Prop)
    (θ : ℝ) (w : C → ℝ) (h : T → C → ℝ) (tw tstar : T)
    (hθ : 0 ≤ θ ∧ θ < 1) (hw : ∀ c : C, 1 - θ ≤ w c ∧ w c ≤ 1)
    (hn : ∀ t : T, candidate t → ∀ c : C, 0 ≤ h t c)
    (htw : candidate tw) (htstar : candidate tstar)
    (hMinWeighted : ∀ t : T, candidate t → weightedExcess w (h tw) ≤ weightedExcess w (h t))
    (_hMinEqual : ∀ t : T, candidate t → totalExcess (h tstar) ≤ totalExcess (h t)) :
    (∀ t : T, candidate t →
      (1 - θ) * totalExcess (h t) ≤ weightedExcess w (h t) ∧
      weightedExcess w (h t) ≤ totalExcess (h t)) ∧
    totalExcess (h tw) ≤ totalExcess (h tstar) / (1 - θ) ∧
    (∀ t : T, candidate t → (weightedExcess w (h t) = 0 ↔ totalExcess (h t) = 0)) := by
  exact DistortionWeights.excess_bound candidate θ w h tw tstar hθ hw hn htw htstar hMinWeighted _hMinEqual

end DistortionWeightsChallenge
