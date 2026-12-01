module

public import PosteriorOptimality.Main

@[expose] public section

namespace PosteriorOptimalityChallenge

open PosteriorOptimality
open scoped BigOperators

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem capacity_symm {I : Type*} (p : I → ℝ) (q : I → I → ℝ) (i j : I) :
    capacity p q i j = capacity p q j i := by
  exact PosteriorOptimality.capacity_symm p q i j

theorem capacity_nonneg {I : Type*} (p : I → ℝ) (q : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i j, 0 ≤ q i j) (i j : I) :
    0 ≤ capacity p q i j := by
  exact PosteriorOptimality.capacity_nonneg p q hp hq i j

theorem flow_cap {I : Type*} (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (i j : I) :
    c i j ≤ capacity p q i j := by
  exact PosteriorOptimality.flow_cap p q c hsym hforward i j

theorem accepted_flow_symm {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y = acceptedFlow a y x := by
  exact PosteriorOptimality.accepted_flow_symm a x y

theorem accepted_flow_le {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y ≤ a x y := by
  exact PosteriorOptimality.accepted_flow_le a x y

theorem blockFlux_mono {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a b : X → X → ℝ)
    (hab : ∀ x y, a x y ≤ b x y) (i j : I) :
    blockFlux model a i j ≤ blockFlux model b i j := by
  exact PosteriorOptimality.blockFlux_mono model a b hab i j

theorem blockFlux_symm {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ)
    (ha : ∀ x y, a x y = a y x) (i j : I) :
    blockFlux model a i j = blockFlux model a j i := by
  exact PosteriorOptimality.blockFlux_symm model a ha i j

theorem mh_block_capacity {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (i j : I) :
    blockFlux model (acceptedFlow a) i j ≤ capacity p q i j := by
  exact PosteriorOptimality.mh_block_capacity model a p q hmass i j

theorem posterior_product_flow (a b r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min (a * r * s) (b * s * r) = min a b * r * s := by
  exact PosteriorOptimality.posterior_product_flow a b r s hr hs

theorem flowEnergy_nonneg {I : Type*} [Fintype I] (c : I → I → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (u : I → ℝ) : 0 ≤ flowEnergy c u := by
  exact PosteriorOptimality.flowEnergy_nonneg c hc u

theorem flowEnergy_ignore_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (c d : I → I → ℝ) (h : ∀ i j, i ≠ j → c i j = d i j) (u : I → ℝ) :
    flowEnergy c u = flowEnergy d u := by
  exact PosteriorOptimality.flowEnergy_ignore_diagonal c d h u

theorem flowEnergy_mono {I : Type*} [Fintype I] (c d : I → I → ℝ)
    (hcd : ∀ i j, c i j ≤ d i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy d u := by
  exact PosteriorOptimality.flowEnergy_mono c d hcd u

theorem flowEnergy_capacity {I : Type*} [Fintype I]
    (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy (capacity p q) u := by
  exact PosteriorOptimality.flowEnergy_capacity p q c hsym hforward u

theorem flowEnergy_compress {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (u : I → ℝ) :
    flowEnergy a (u ∘ model) = flowEnergy (blockFlux model a) u := by
  exact PosteriorOptimality.flowEnergy_compress model a u

theorem mh_energy_domination {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (u : I → ℝ) :
    flowEnergy (acceptedFlow a) (u ∘ model) ≤ flowEnergy (capacity p q) u := by
  exact PosteriorOptimality.mh_energy_domination model a p q hmass u

theorem energy_sub (E : Energy V) (u v : V) :
    E.form (u - v) (u - v) = E.form u u - 2 * E.form v u + E.form v v := by
  exact PosteriorOptimality.energy_sub E u v

theorem score_gap (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) :
    f u - score E f v = E.form (v - u) (v - u) := by
  exact PosteriorOptimality.score_gap E f u hu v

theorem score_le_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) : score E f v ≤ f u := by
  exact PosteriorOptimality.score_le_poisson E f u hu v

theorem score_at_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) : score E f u = f u := by
  exact PosteriorOptimality.score_at_poisson E f u hu

theorem score_lift_le (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u) (u : W) :
    score coarse h u ≤ score fine f (J u) := by
  exact PosteriorOptimality.score_lift_le fine coarse f h J pairing domination u

theorem upper_bound_transfer (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u)
    (B : ℝ) (bound : ∀ v, score fine f v ≤ B) :
    ∀ u, score coarse h u ≤ B := by
  exact PosteriorOptimality.upper_bound_transfer fine coarse f h J pairing domination B bound

theorem variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    2 * (coarse.form v v - fine.form (J v) (J v)) ≤
      varianceValue f u stationaryVariance - varianceValue h v stationaryVariance := by
  exact PosteriorOptimality.variance_gap fine coarse f h J pairing u v hu hv stationaryVariance

theorem posterior_variance_optimality (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue h v stationaryVariance ≤ varianceValue f u stationaryVariance := by
  exact PosteriorOptimality.posterior_variance_optimality fine coarse f h J pairing domination u v hu hv stationaryVariance

theorem exact_variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance - varianceValue h v stationaryVariance =
      2 * (coarse.form v v - fine.form (J v) (J v)) +
      2 * fine.form (J v - u) (J v - u) := by
  exact PosteriorOptimality.exact_variance_gap fine coarse f h J pairing u v hu hv stationaryVariance

theorem variance_equality_iff (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance = varianceValue h v stationaryVariance ↔
      coarse.form v v = fine.form (J v) (J v) ∧
      fine.form (J v - u) (J v - u) = 0 := by
  exact PosteriorOptimality.variance_equality_iff fine coarse f h J pairing domination u v hu hv stationaryVariance

end PosteriorOptimalityChallenge
