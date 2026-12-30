module

public import Mathlib

/-! Cost, overlap normalization and the fixed weighted objective. -/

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
