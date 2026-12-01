import TransversalSTAR

namespace TransversalSTARChallenge

open TransversalSTAR
open scoped BigOperators

theorem literal_pruning_depth {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (T : TransversalSTAR.Tree α) (u : σ → α) (i j : σ) :
    TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)) = prunedDepth u i j T := by
  exact depth_after_literal_pruning T u i j

theorem occupancy_formula {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedDepth q T i j = fastDepth q i j T := by
  exact projection_formula q hq T hT i j hij

theorem literal_star_average {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = ∑ u : σ → α, jointWeight q u *
      (2 * ((Fintype.card σ : ℝ) -
        TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)))) := by
  exact star_literal_average q hq T i j hij

theorem uniform_region_count {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (samples : σ → Finset α) (s : σ) (C : Finset α) :
    regionMass (uniformChoice samples) s C =
      ((samples s ∩ C).card : ℝ) / (samples s).card := by
  exact uniformChoice_region samples s C

theorem conditional_variance_identity {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    sampledRisk p q f μ = projectedRisk p q f μ + residualRisk p q f := by
  exact risk_decomposition p q f hq μ

theorem all_contrasts_improve {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (X : Ω → U → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (c : K → ℝ) (μ : ℝ) :
    (∑ ω, p ω * ((∑ k, c k * conditionalMean q (fun ω u => X ω u k) ω) - μ)^2)
      ≤ sampledRisk p q (contrast c X) μ := by
  exact contrast_domination p q X hp hq0 hq c μ

theorem restriction_expectation {Ω U τ : Type*} [Fintype Ω] [Fintype U]
    [Fintype τ] [DecidableEq τ] (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) =
      ∑ t, pushforward p q r t * f t := by
  exact pushforward_expectation p q r f

theorem no_scalar_correction :
    ¬∃ w c : ℝ, ∀ i j : Fin 4, i ≠ j → w * witnessRaw i j + c = witnessProjected i j := by
  exact scalar_reweighting_impossible

end TransversalSTARChallenge
