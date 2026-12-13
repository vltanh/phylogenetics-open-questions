import ComplexityInformation.Defs

open scoped Topology

set_option autoImplicit false

namespace ComplexityInformationChallenge

open ComplexityInformation

open scoped BigOperators
open Filter

theorem canonical_posterior {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (T : Trial A B C.prior) :
    (∀ b, signalMass C (canonicalSignal C T) b = T.weight b) ∧
      (∀ b x, 0 < T.weight b → posterior C (canonicalSignal C T) b x = T.belief b x) := by
  sorry

theorem information_balance {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (d : ℕ) :
    complexity C K d = ((d : ℝ) / 2) * edgeInfo C K K - starTC C K d := by
  sorry

theorem exact_sphere_entropy {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) (hk : 1 ≤ k) :
    complexity C (layerSignal C k n) (k + 1) =
      entropy (starSignalMass (j := k + 1) C (layerSignal C k n)) -
        ((k + 1 : ℝ) / 2) * entropy (acrossEdge C (layerSignal C k n) (layerSignal C k n)) := by
  sorry

theorem depth_refinement {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) (hk : 1 ≤ k) :
    let B := layerSignal C k n
    let D := layerSignal C k (n + 1)
    let e := edgeInfo C B B
    let e' := edgeInfo C B D
    complexity C B (k + 1) =
      layerEntropy C k (n + 1) - k * layerEntropy C k n +
        (((k + 1 : ℝ) / 2) - 1) * e + (e - e') ∧
      0 ≤ e - e' ∧ e - e' ≤ e - edgeInfo C D D := by
  sorry

theorem boundary_entropy_correction {A : Type} [Fintype A]
    (C : Broadcast A) (k : ℕ) (hk : 2 ≤ k) :
    ∃ h c i s : ℝ,
      Tendsto (fun n => layerEntropy C k n - (k : ℝ)^n * h) atTop (𝓝 c) ∧
      Tendsto (fun n => edgeInfo C (layerSignal C k n) (layerSignal C k n)) atTop (𝓝 i) ∧
      Tendsto (fun n => complexity C (layerSignal C k n) (k + 1)) atTop (𝓝 s) ∧
      s = (k - 1 : ℝ) * (i / 2 - c) := by
  sorry

theorem fixed_point_bethe_balance {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (k : ℕ) (hk : 1 ≤ k)
    (hfix : fixedPoint C K k) :
    complexity C K (k + 1) =
      (((k + 1 : ℝ) / 2) * entropy (edgeSpins C) - k * entropy C.prior) -
      (((k + 1 : ℝ) / 2) * edgeEntropy C K - k * vertexEntropy C K (k + 1)) := by
  sorry

end ComplexityInformationChallenge
