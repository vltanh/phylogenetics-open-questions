module

public import NegativeComplexity.Defs

@[expose] public section

open scoped BigOperators

namespace NegativeComplexity

theorem binary_normalizations {d : ℕ} (lambda a b : ℝ) (m : Fin d → ℝ) :
    rawEdge lambda a b / rawEdge lambda 0 0 = edgeWeight lambda a b ∧
      rawVertex lambda m / rawVertex lambda (fun _ : Fin d => 0) = vertexWeight lambda m := by
  sorry

theorem log_interval (w : ℝ) (N : ℕ) (h : 0 < w) :
    let z := (w - 1) / (w + 1)
    |Real.log w - 2 * (∑ i ∈ Finset.range N, z^(2*i+1) / (2*(i : ℝ)+1))| ≤
      2 * |z|^(2*N+1) / ((2*(N : ℝ)+1) * (1-z^2)) := by
  sorry

theorem color_invariant_complexity {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w m : A → ℝ) (hs : colorInvariant w m) :
    complexity k lambda w m = complexity k (-lambda) w m := by
  sorry

theorem binary_entropy_contraction (m lambda : ℝ) (hm : |m| ≤ 1) (hl : |lambda| ≤ 1) :
    entropyGap (lambda * m) ≤ lambda^2 * entropyGap m := by
  sorry

theorem information_one_step (k : ℕ) (lambda : ℝ) (hl : |lambda| ≤ 1) (l : ℕ) :
    information k lambda (l+1) ≤ (k : ℝ)*lambda^2*information k lambda l := by
  sorry

theorem strict_nonreconstruction (k : ℕ) (lambda : ℝ)
    (hl : |lambda| ≤ 1) (hKS : (k : ℝ) * lambda^2 < 1) :
    (∀ l, information k lambda l ≤ ((k : ℝ) * lambda^2)^l * Real.log 2) ∧
      ¬ reconstructible k lambda := by
  sorry

theorem explicit_negative :
    consistent trialWeight trialMagnetization ∧
      (∀ a, |trialMagnetization a| < 1) ∧
      -8 / 10^6 < complexity 4 trialLambda trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < -7 / 10^6 := by
  sorry

theorem witness_strictly_subcritical : (4 : ℝ) * trialLambda^2 = 9801/10000 ∧
    (4 : ℝ) * trialLambda^2 < 1 := by
  sorry

theorem binary_counterexample :
    consistent trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < 0 ∧
      ¬ reconstructible 4 trialLambda := by
  sorry

end NegativeComplexity
