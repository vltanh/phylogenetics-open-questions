import CladeLaws.Defs

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace CladeLaws

theorem PlaneTree.weight_pos (t : PlaneTree) : 0 < t.weight := by
  sorry

theorem shapeSum_split (n : ℕ) (f : PlaneTree → ℂ) (hn : 2 ≤ n) :
    shapeSum n f =
      (∑ i ∈ Finset.Ico 1 n, ∑ l ∈ shapes i, ∑ r ∈ shapes (n-i),
        (l.weight : ℂ) * (r.weight : ℂ) * f (.fork l r)) / ((n : ℂ)-1) := by
  sorry

theorem exact_pgf {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks) (z : Fin d → ℂ) :
    pgf marks z 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ((n : ℂ) - 1) * pgf marks z n =
        rootMarker marks z n * daughterConvolution marks z n := by
  sorry

theorem pgf_one {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks) (n : ℕ) (hn : 1 ≤ n) :
    pgf marks (fun _ => 1) n = 1 := by
  sorry

theorem riccati_coefficient {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) (n : ℕ) :
    (n + 1 : ℂ) * pgf marks z (n + 2) =
      (∑ i ∈ Finset.range (n + 1), pgf marks z (i + 1) * pgf marks z (n - i + 1)) +
      correctionCoefficient marks z n := by
  sorry

theorem mass_pos_iff {d : ℕ} (marks : Fin d → ℕ) (n : ℕ) (c : Profile d) :
    0 < mass marks n c ↔ ∃ t ∈ shapes n, profile marks t = c := by
  sorry

theorem full_lattice_differences {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (maxSize : ℕ) (hmax : ∀ j, marks j ≤ maxSize) (axis : Fin d) :
    ∃ a b : PlaneTree, a ∈ shapes (2 * maxSize + 1) ∧ b ∈ shapes (2 * maxSize + 1) ∧
      ∀ j, profile marks a j - profile marks b j = if j = axis then 1 else 0 := by
  sorry

theorem formal_log_derivative {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) :
    kernelSeries marks z * pgfSeries marks z = -(PowerSeries.derivative (kernelSeries marks z)) := by
  sorry

theorem block_variance_pos {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (maxSize : ℕ) (hmax : ∀ j, marks j ≤ maxSize) (weights : Fin d → ℝ)
    (hw : weights ≠ 0) :
    0 < scoreVariance marks weights (2*maxSize+1) := by
  sorry

end CladeLaws
