module

public import Mathlib

/-! Comparing binary matrix factors over shared taxa using reversible step counts.
The statements cover the two free-state pruning rules, normalized distortion,
fixed factor weights, and the excess bound for an optimum of the weighted score. -/

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace DistortionWeights

def change (a b : Bool) : ℕ := if a = b then 0 else 1

structure ScoredGraph (V : Type*) where
  edges : Finset (V × V)
  label : V → Option Bool

def IsConnected {V : Type*} (G : ScoredGraph V) : Prop :=
  ∀ color : V → Bool, (∀ e ∈ G.edges, color e.1 = color e.2) →
    ∀ u v : V, color u = color v

def ObservedAreLeaves {V : Type*} (G : ScoredGraph V) : Prop := by
  classical
  exact ∀ (v : V) (state : Bool), G.label v = some state →
    (G.edges.filter (fun e => e.1 = v ∨ e.2 = v)).card = 1

def Extends {V : Type*} (G : ScoredGraph V) (color : V → Bool) : Prop :=
  ∀ (v : V) (state : Bool), G.label v = some state → color v = state

def graphCost {V : Type*} (G : ScoredGraph V) (color : V → Bool) : ℕ :=
  ∑ e ∈ G.edges, change (color e.1) (color e.2)

def HasMinimum {V : Type*} (G : ScoredGraph V) (s : ℕ) : Prop :=
  (∃ color : V → Bool, Extends G color ∧ graphCost G color = s) ∧
  (∀ color : V → Bool, Extends G color → s ≤ graphCost G color)

noncomputable def stateCount {V : Type*} [Fintype V] (G : ScoredGraph V) (b : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => G.label v = some b)).card

noncomputable def distortion (s g : ℝ) : ℝ := (s - 1) / (g - 1)

noncomputable def fixedWeight {J : Type*} (θ : ℝ) (informative : Finset J) (loss : J → ℝ) : ℝ :=
  1 - θ * ((∑ j ∈ informative, loss j) / (informative.card : ℝ))

noncomputable def totalExcess {C : Type*} [Fintype C] (h : C → ℝ) : ℝ :=
  ∑ c : C, h c

noncomputable def weightedExcess {C : Type*} [Fintype C] (w h : C → ℝ) : ℝ :=
  ∑ c : C, w c * h c

end DistortionWeights
-- END SHARED DEFINITIONS

namespace DistortionWeightsChallenge

open DistortionWeights

theorem remove_free_leaf (a : Bool) : min (change a false) (change a true) = 0 := by
  sorry

theorem suppress_free_vertex (a b : Bool) :
    min (change a false + change false b) (change a true + change true b) = change a b := by
  sorry

theorem step_bounds {V : Type*} [Fintype V] (G : ScoredGraph V) (s : ℕ)
    (hConnected : IsConnected G) (hLeaves : ObservedAreLeaves G)
    (h0 : 0 < stateCount G false) (h1 : 0 < stateCount G true)
    (hMin : HasMinimum G s) :
    1 ≤ s ∧ s ≤ min (stateCount G false) (stateCount G true) := by
  sorry

theorem normalized_loss (s g : ℝ) (hLow : 1 ≤ s) (hHigh : s ≤ g) (hInformative : 1 < g) :
    0 ≤ distortion s g ∧ distortion s g ≤ 1 := by
  sorry

theorem weight_bounds {J : Type*} (θ : ℝ) (informative : Finset J) (loss : J → ℝ)
    (hθ : 0 ≤ θ ∧ θ < 1) (hLoss : ∀ j ∈ informative, 0 ≤ loss j ∧ loss j ≤ 1) :
    (1 - θ ≤ fixedWeight θ informative loss ∧ fixedWeight θ informative loss ≤ 1) ∧
    (informative = ∅ → fixedWeight θ informative loss = 1) := by
  sorry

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
  sorry

end DistortionWeightsChallenge
