import KimuraMimic.Kernels

/-!
# A rational certificate on the actual observed site-pattern probabilities

All finite arithmetic is over the reals with rational constants. `norm_num`
produces ordinary proof terms; no external arithmetic oracle or native
decision procedure is used. No theorem replaces the model by formal
Fourier variables. The main identity sums the actual hidden labels.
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

set_option maxHeartbeats 0 in
theorem source_stochastic (a b c : Bool) (e : Edge) :
    StochasticPositive (sourceEdges a b c e) := by
  constructor
  · intro i j
    cases a <;> cases b <;> cases c <;> fin_cases e <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [sourceEdges, fidelity, kimura]
  · intro i
    cases a <;> cases b <;> cases c <;> fin_cases e <;> fin_cases i <;>
      norm_num [sourceEdges, fidelity, kimura, Fin.sum_univ_succ]

theorem target_stochastic (e : Edge) : StochasticPositive (targetEdges e) := by
  constructor
  · intro i j
    fin_cases e <;> fin_cases i <;> fin_cases j <;>
      norm_num [targetEdges, targetFidelity, jukesCantor]
  · intro i
    fin_cases e <;> fin_cases i <;>
      norm_num [targetEdges, targetFidelity, jukesCantor, Fin.sum_univ_succ]

/-- The finite identity is checked directly in the original 256 coordinates.
Both internal labels, all eight classes, and the root mass are explicit. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_mimicry (x₁ x₂ x₃ x₄ : State) :
    mixture x₁ x₂ x₃ x₄ = quartet13 targetEdges x₁ x₂ x₃ x₄ := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;>
    norm_num [mixture, classWeight, weight, quartet12, quartet13,
      sourceEdges, targetEdges, fidelity, targetFidelity, kimura,
      jukesCantor, Fintype.sum_bool, Fin.sum_univ_succ]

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
set_option maxHeartbeats 0 in
theorem components_distinct (a b c a' b' c' : Bool)
    (h : ∀ x₁ x₂ x₃ x₄,
      quartet12 (sourceEdges a b c) x₁ x₂ x₃ x₄ =
      quartet12 (sourceEdges a' b' c') x₁ x₂ x₃ x₄) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h₁ := h 0 0 0 1
  have h₂ := h 0 0 0 2
  have h₃ := h 0 0 0 3
  cases a <;> cases b <;> cases c <;>
    cases a' <;> cases b' <;> cases c' <;>
    norm_num [quartet12, sourceEdges, fidelity, kimura,
      Fin.sum_univ_succ] at h₁ h₂ h₃ ⊢

end KimuraMimic
