module

public import FocalFusion.Defs

set_option autoImplicit false

public section

namespace FocalFusion

open scoped BigOperators

theorem adjacentMarginalPropagation {K : Type*} [Fintype K]
    (μ ν : K → ℝ) (γ τ : K → K → ℝ)
    (hColumn : ∀ b, ν b = ∑ a, γ a b)
    (hKernel : ∀ a b, μ a * τ a b = γ a b) :
    ∀ b, (∑ a, μ a * τ a b) = ν b := by
  sorry

theorem priorCorrection {I X : Type*} [Fintype I] [Nonempty I]
    (prior : X → ℝ) (likelihood posterior : I → X → ℝ) (norm : I → ℝ) (x : X)
    (hPrior : 0 < prior x) (_hNorm : ∀ i, 0 < norm i)
    (hBayes : ∀ i, norm i * posterior i x = prior x * likelihood i x) :
    (∏ i, norm i) * ((∏ i, posterior i x) / prior x ^ (Fintype.card I - 1)) =
      prior x * (∏ i, likelihood i x) := by
  sorry

theorem spanCertificate {D : Type*} [Fintype D]
    (reachable : Set (D → ℝ)) (total next : D → ℝ) (τ : ℝ)
    (hNonneg : ∀ v ∈ reachable, 0 ≤ dot v total)
    (hZero : ∀ v ∈ reachable, dot v total = 0 → dot v next = 0) :
    (∀ v ∈ reachable, 0 < dot v total → dot v next / dot v total = τ) ↔
      ∀ v ∈ Submodule.span ℝ reachable, dot v (next - τ • total) = 0 := by
  sorry

theorem independentTensorTransition {I J : Type*} [Fintype I] [Fintype J]
    (left : I → ℝ) (right : J → ℝ) (a : I → ℝ) (b : J → ℝ) :
    (∑ ij : I × J, (left ij.1 * right ij.2) * (a ij.1 * b ij.2)) =
      (∑ i, left i * a i) * (∑ j, right j * b j) := by
  sorry

theorem expectedRewardByMarginals {T W K : Type*} [Fintype T] [Fintype W] [DecidableEq K]
    (law : W → ℝ) (evaluate : T → W → K) (prediction : T → K) :
    (∑ w, law w * (∑ i, if evaluate i w = prediction i then (1 : ℝ) else 0)) =
      ∑ i, ∑ w, if evaluate i w = prediction i then law w else 0 := by
  sorry

theorem completionMassUpperBound {W : Type*}
    (mass : W → ℝ) (completions : Finset W) (word : W)
    (hNonnegative : ∀ w ∈ completions, 0 ≤ mass w) (hWord : word ∈ completions) :
    mass word ≤ completions.sum mass := by
  sorry

theorem identicalParityAdjacencies (s : ℝ) (i : Fin 2) (a b : Bool) :
    edgeMarginal (firstLaw s) i a b = 1 / 4 := by
  sorry

theorem positive_focal_laws :
    (∑ z, firstLaw 1 z) = 1 ∧ (∑ z, firstLaw (-1) z) = 1 ∧
    (∑ z, secondLaw z) = 1 ∧
    (∑ z, fusedLaw 1 z) = 1 ∧ (∑ z, fusedLaw (-1) z) = 1 ∧
    ∀ z, 0 < firstLaw 1 z ∧ 0 < firstLaw (-1) z ∧ 0 < secondLaw z ∧
      0 < fusedLaw 1 z ∧ 0 < fusedLaw (-1) z := by
  sorry

theorem differingFusedNodeMarginals :
    nodeMarginal (fusedLaw 1) 0 true = 19 / 50 ∧
      nodeMarginal (fusedLaw (-1)) 0 true = 31 / 50 := by
  sorry

theorem distinctParityDecisions :
    UniqueBest (fusedLaw 1) plusWord ∧ UniqueBest (fusedLaw (-1)) minusWord ∧
    UniqueBest (nodeUtility (fusedLaw 1)) plusWord ∧
    UniqueBest (nodeUtility (fusedLaw (-1))) minusWord ∧
    UniqueBest (edgeUtility (fusedLaw 1)) plusWord ∧
    UniqueBest (edgeUtility (fusedLaw (-1))) minusWord := by
  sorry

end FocalFusion
