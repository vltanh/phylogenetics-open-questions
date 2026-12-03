import Mathlib

set_option autoImplicit false

namespace FocalFusionChallenge

open scoped BigOperators

noncomputable def dot {D : Type*} [Fintype D] (v w : D → ℝ) : ℝ :=
  ∑ j, v j * w j

abbrev Word := Fin 3 → Bool

noncomputable def parity (z : Word) : ℝ :=
  ∏ i, if z i then (-1 : ℝ) else 1

noncomputable def firstLaw (s : ℝ) (z : Word) : ℝ :=
  (1 + (4 / 5 : ℝ) * s * parity z) / 8

noncomputable def secondLaw (z : Word) : ℝ :=
  (1 / 2 : ℝ) * (if z 1 then 3 / 4 else 1 / 4) * (if z 2 then 4 / 5 else 1 / 5)

noncomputable def fusedLaw (s : ℝ) (z : Word) : ℝ :=
  8 * firstLaw s z * secondLaw z

noncomputable def nodeMarginal (law : Word → ℝ) (i : Fin 3) (a : Bool) : ℝ :=
  ∑ z : Word, if z i = a then law z else 0

noncomputable def edgeMarginal (law : Word → ℝ) (i : Fin 2) (a b : Bool) : ℝ :=
  ∑ z : Word, if z i.castSucc = a ∧ z i.succ = b then law z else 0

noncomputable def nodeUtility (law : Word → ℝ) (prediction : Word) : ℝ :=
  ∑ i, nodeMarginal law i (prediction i)

noncomputable def edgeUtility (law : Word → ℝ) (prediction : Word) : ℝ :=
  ∑ i : Fin 2, edgeMarginal law i (prediction i.castSucc) (prediction i.succ)

def UniqueBest {W : Type*} (score : W → ℝ) (target : W) : Prop :=
  ∀ z, z ≠ target → score z < score target

def plusWord : Word := fun i => decide (i.val ≠ 0)
def minusWord : Word := fun _ => true


open scoped BigOperators

noncomputable section

theorem adjacentMarginalPropagation {K : Type*} [Fintype K]
    (μ ν : K → ℝ) (γ τ : K → K → ℝ)
    (hColumn : ∀ b, ν b = ∑ a, γ a b)
    (hKernel : ∀ a b, μ a * τ a b = γ a b) :
    ∀ b, (∑ a, μ a * τ a b) = ν b := by
  sorry

theorem priorCorrection {I X : Type*} [Fintype I] [Nonempty I]
    (prior : X → ℝ) (likelihood posterior : I → X → ℝ) (norm : I → ℝ) (x : X)
    (hPrior : 0 < prior x) (hNorm : ∀ i, 0 < norm i)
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

end

end FocalFusionChallenge
