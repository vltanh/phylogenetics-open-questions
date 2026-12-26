import NetworkPrecision.Core

open scoped BigOperators

namespace NetworkPrecision

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

theorem finite_length_coupling (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2) :
    switchTV N length ≤ 1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ∧
      1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ≤
        ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  sorry

theorem marginal_switch_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) :
    |topologyMass N length g - switchMass N g| ≤
      ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  sorry

theorem integer_gap_lengths (N : BinaryNetwork n X) :
    (∀ x, vertexAge N (N.leaf x) = 0) ∧
    (∀ e : Edge N, (gapLength N : ℝ) ≤ integerLength N e.1.1 e.1.2) := by
  sorry

theorem scaled_likelihood_gap (N : BinaryNetwork n X) (g : Clades X) :
    |topologyMass N (integerLength N) g - switchMass N g| ≤ switchUnit N / 8 ∧
    (switchCount N g = 0 → topologyMass N (integerLength N) g ≤ switchUnit N / 8) ∧
    (0 < switchCount N g → 7 * switchUnit N / 8 ≤ topologyMass N (integerLength N) g) := by
  sorry

theorem relative_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤
      topologyMass N (integerLength N) g / 4) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  sorry

theorem absolute_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  sorry

theorem additive_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (f : Clades X → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1)
    (s : ℕ) (eps delta : ℝ) (heps : 0 < eps ∧ eps < 1) (hdelta : 0 < delta ∧ delta < 1)
    (hs : Real.log (2 / delta) / (2 * eps ^ 2) ≤ (s : ℝ)) :
    failureMass N length f s eps false ≤ delta := by
  sorry

theorem indicator_relative_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) (pStar : ℝ) (hp : 0 < pStar ∧ pStar ≤ topologyMass N length g)
    (s : ℕ) (zeta delta : ℝ) (hzeta : 0 < zeta ∧ zeta < 1)
    (hdelta : 0 < delta ∧ delta < 1)
    (hs : 3 * Real.log (2 / delta) / (zeta ^ 2 * pStar) ≤ (s : ℝ)) :
    failureMass N length (fun tree => if tree = g then 1 else 0) s zeta true ≤ delta := by
  sorry

end NetworkPrecision
