module

public import Mathlib

@[expose] public section

namespace PosteriorOptimality

open scoped BigOperators

/-- A nonnegative symmetric bilinear energy, including reversible Dirichlet forms. -/
structure Energy (V : Type*) [AddCommGroup V] [Module ℝ V] where
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ u v, form u v = form v u
  nonneg : ∀ u, 0 ≤ form u u

def score {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V) : ℝ :=
  2 * f u - E.form u u

/-- A weak Poisson equation. This is a linear equation, not a variance assertion. -/
def Poisson {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V) : Prop :=
  ∀ v, E.form u v = f v

def varianceValue {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (u : V) (stationaryVariance : ℝ) : ℝ :=
  2 * f u - stationaryVariance

noncomputable def flowEnergy {I : Type*} [Fintype I]
    (c : I → I → ℝ) (u : I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, c i j * (u i - u j) ^ 2

def capacity {I : Type*} (p : I → ℝ) (q : I → I → ℝ) (i j : I) : ℝ :=
  min (p i * q i j) (p j * q j i)

def acceptedFlow {X : Type*} (a : X → X → ℝ) (x y : X) : ℝ :=
  min (a x y) (a y x)

def blockFlux {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (i j : I) : ℝ :=
  ∑ x, ∑ y, if model x = i ∧ model y = j then a x y else 0

end PosteriorOptimality

namespace PosteriorOptimalityChallenge

open PosteriorOptimality
open scoped BigOperators

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem capacity_symm {I : Type*} (p : I → ℝ) (q : I → I → ℝ) (i j : I) :
    capacity p q i j = capacity p q j i := by
  sorry

theorem capacity_nonneg {I : Type*} (p : I → ℝ) (q : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i j, 0 ≤ q i j) (i j : I) :
    0 ≤ capacity p q i j := by
  sorry

theorem flow_cap {I : Type*} (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (i j : I) :
    c i j ≤ capacity p q i j := by
  sorry

theorem accepted_flow_symm {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y = acceptedFlow a y x := by
  sorry

theorem accepted_flow_le {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y ≤ a x y := by
  sorry

theorem blockFlux_mono {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a b : X → X → ℝ)
    (hab : ∀ x y, a x y ≤ b x y) (i j : I) :
    blockFlux model a i j ≤ blockFlux model b i j := by
  sorry

theorem blockFlux_symm {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ)
    (ha : ∀ x y, a x y = a y x) (i j : I) :
    blockFlux model a i j = blockFlux model a j i := by
  sorry

theorem mh_block_capacity {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (i j : I) :
    blockFlux model (acceptedFlow a) i j ≤ capacity p q i j := by
  sorry

theorem posterior_product_flow (a b r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min (a * r * s) (b * s * r) = min a b * r * s := by
  sorry

theorem flowEnergy_nonneg {I : Type*} [Fintype I] (c : I → I → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (u : I → ℝ) : 0 ≤ flowEnergy c u := by
  sorry

theorem flowEnergy_ignore_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (c d : I → I → ℝ) (h : ∀ i j, i ≠ j → c i j = d i j) (u : I → ℝ) :
    flowEnergy c u = flowEnergy d u := by
  sorry

theorem flowEnergy_mono {I : Type*} [Fintype I] (c d : I → I → ℝ)
    (hcd : ∀ i j, c i j ≤ d i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy d u := by
  sorry

theorem flowEnergy_capacity {I : Type*} [Fintype I]
    (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy (capacity p q) u := by
  sorry

theorem flowEnergy_compress {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (u : I → ℝ) :
    flowEnergy a (u ∘ model) = flowEnergy (blockFlux model a) u := by
  sorry

theorem mh_energy_domination {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (u : I → ℝ) :
    flowEnergy (acceptedFlow a) (u ∘ model) ≤ flowEnergy (capacity p q) u := by
  sorry

theorem energy_sub (E : Energy V) (u v : V) :
    E.form (u - v) (u - v) = E.form u u - 2 * E.form v u + E.form v v := by
  sorry

theorem score_gap (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) :
    f u - score E f v = E.form (v - u) (v - u) := by
  sorry

theorem score_le_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) : score E f v ≤ f u := by
  sorry

theorem score_at_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) : score E f u = f u := by
  sorry

theorem score_lift_le (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u) (u : W) :
    score coarse h u ≤ score fine f (J u) := by
  sorry

theorem upper_bound_transfer (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u)
    (B : ℝ) (bound : ∀ v, score fine f v ≤ B) :
    ∀ u, score coarse h u ≤ B := by
  sorry

theorem variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    2 * (coarse.form v v - fine.form (J v) (J v)) ≤
      varianceValue f u stationaryVariance - varianceValue h v stationaryVariance := by
  sorry

theorem posterior_variance_optimality (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue h v stationaryVariance ≤ varianceValue f u stationaryVariance := by
  sorry

theorem exact_variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance - varianceValue h v stationaryVariance =
      2 * (coarse.form v v - fine.form (J v) (J v)) +
      2 * fine.form (J v - u) (J v - u) := by
  sorry

theorem variance_equality_iff (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance = varianceValue h v stationaryVariance ↔
      coarse.form v v = fine.form (J v) (J v) ∧
      fine.form (J v - u) (J v - u) = 0 := by
  sorry

end PosteriorOptimalityChallenge
