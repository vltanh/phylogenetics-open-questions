import TransversionCount.Coordinates
import TransversionCount.Extremum
import TransversionCount.UnrootedCaterpillar

/-! Public statements corresponding to the manuscript's numbered results.
Complete proof source; source-reviewed and deliberately not compiled. -/

noncomputable section
open scoped BigOperators

namespace TransversionCount

theorem source_parameterization (M : Matrix4) :
    Balanced M ↔ ∃ p : Params, sourceMatrix p = M :=
  balanced_iff_parameters M

theorem positive_interpolation (j : Fin 7) (a b : Letter) :
    (1/8 : ℝ) ≤ sourceMatrix (frameParams j) a b ∧
      sourceMatrix (frameParams j) a b ≤ (3/8 : ℝ) :=
  frame_entries j a b

theorem elementary_from_positive (i : Fin 7) (x : Vec) :
    elementary i x = ∑ j : Fin 7, frameWeights i j • positiveFrame j x :=
  elementary_interpolation i x

namespace Tree

theorem source_model_exact (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ t.OrdinaryInvariant v :=
  mem_invariantSpace_iff_ordinary t v

theorem complete_observable_basis (t : Tree) (v : t.Word → ℝ) :
    t.OrdinaryInvariant v ↔ ∀ w, t.state w ≠ .zero → v w = 0 :=
  ordinary_iff_coordinates t v

theorem complete_pattern_basis (t : Tree) (f : t.Word → ℝ) :
    f ∈ t.PatternInvariantSpace ↔
      ∀ w, t.state w ≠ .zero → t.inverseObservableMap f w = 0 := by
  have h := mem_patternInvariantSpace_iff t (t.inverseObservableMap f)
  rw [observableMap_inverseObservableMap] at h
  exact h.trans (mem_invariantSpace_iff_coordinates t _)

theorem tensor_basis_inverse (t : Tree) (f : t.Word → ℝ) :
    t.observableMap (t.inverseObservableMap f) = f :=
  observableMap_inverseObservableMap t f

theorem count_formula (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = 4^t.leaves - t.recursiveSurvivors := by
  rw [pattern_dimension, dimension_compute]

theorem count_recurrence (l r : Tree) :
    (Tree.fork l r).survivors + 2*l.leaves*r.leaves = l.survivors*r.survivors :=
  survivors_fork l r

theorem exact_merge_count (t : Tree) : t.merges+1 = t.leaves :=
  merge_count t

theorem sharp_minimum (t : Tree) :
    (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ≤
      (Module.finrank ℝ t.PatternInvariantSpace:ℚ) := by
  rw [pattern_dimension]
  exact minimum_invariant_dimension t

theorem sharp_equality (t : Tree) :
    (Module.finrank ℝ t.PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ↔ t.Caterpillar := by
  rw [pattern_dimension]
  exact minimum_equality_iff t

theorem caterpillar_attainment (n : ℕ) :
    (Module.finrank ℝ (comb n).PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^(n+1)-6*(n+1)-2)/9 := by
  rw [pattern_dimension]
  exact comb_dimension n

end Tree
end TransversionCount
