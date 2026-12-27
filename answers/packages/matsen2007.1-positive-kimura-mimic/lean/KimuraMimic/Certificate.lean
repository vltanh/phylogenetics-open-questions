import KimuraMimic.Kernels
import KimuraMimic.RationalCertificate

/-!
# A rational certificate on the actual observed site-pattern probabilities

The finite certificate evaluates the literal model over the rationals in the
Lean kernel and transports the result to the real transition matrices.
The equality includes every observed pattern and both hidden vertices.
-/

namespace KimuraMimic

noncomputable section
open scoped BigOperators

theorem fidelity_strict (b : Bool) (e : Edge) :
    0 < fidelity b e ∧ fidelity b e < 1 := by
  cases b <;> fin_cases e <;> norm_num [fidelity]

theorem target_strict (e : Edge) :
    0 < targetFidelity e ∧ targetFidelity e < 1 := by
  fin_cases e <;> norm_num [targetFidelity]

theorem weights_positive (a b c : Bool) : 0 < classWeight a b c := by
  cases a <;> cases b <;> cases c <;> norm_num [classWeight, weight]

theorem weights_sum :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, classWeight a b c) = 1 := by
  norm_num [classWeight, weight, Fintype.sum_bool]

theorem source_continuous (a b c : Bool) (e : Edge) :
    StrictCT (sourceEdges a b c e) := by
  exact kimura_strictCT (fidelity_strict a e) (fidelity_strict b e)
    (fidelity_strict c e)

theorem target_continuous (e : Edge) : StrictCT (targetEdges e) := by
  exact jc_strictCT (target_strict e)

theorem source_stochastic (a b c : Bool) (e : Edge) :
    StochasticPositive (sourceEdges a b c e) :=
  rational_source_stochastic a b c e

theorem target_stochastic (e : Edge) : StochasticPositive (targetEdges e) :=
  rational_target_stochastic e

/-- The equality sums both internal labels, all eight classes, and the root mass. -/
theorem exact_mimicry (x₁ x₂ x₃ x₄ : State) :
    mixture x₁ x₂ x₃ x₄ = quartet13 targetEdges x₁ x₂ x₃ x₄ :=
  rational_mimic_certificate x₁ x₂ x₃ x₄

/-- Eight strictly positive-rate Kimura classes on split 12|34 exactly
mimic a strictly positive-rate Jukes--Cantor tree on split 13|24. -/
theorem positive_kimura_mimic : PositiveKimuraMimic := by
  exact ⟨weights_positive, weights_sum, source_continuous, target_continuous,
    source_stochastic, target_stochastic, target_strict, exact_mimicry⟩

/-- No source or target edge transition is singular. -/
theorem all_edges_invertible :
    (∀ a b c e, IsUnit (sourceEdges a b c e)) ∧
    (∀ e, IsUnit (targetEdges e)) := by
  constructor
  · intro a b c e
    exact strictCT_isUnit (source_continuous a b c e)
  · intro e
    exact strictCT_isUnit (target_continuous e)

/-- In particular the target internal edge has positive, finite length. -/
theorem target_internal_positive :
    0 < -Real.log (targetFidelity 4) / 4 := by
  have := Real.log_neg (target_strict 4).1 (target_strict 4).2
  linarith

/-- The eight classes give different observed distributions, rather than
repeated copies inserted to inflate the class count. Three coordinates
already distinguish them. -/
theorem components_distinct (a b c a' b' c' : Bool)
    (h : ∀ x₁ x₂ x₃ x₄,
      quartet12 (sourceEdges a b c) x₁ x₂ x₃ x₄ =
      quartet12 (sourceEdges a' b' c') x₁ x₂ x₃ x₄) :
    a = a' ∧ b = b' ∧ c = c' := by
  exact rational_components_distinct a b c a' b' c' (fun d => h 0 0 0 d)

end
end KimuraMimic
