import ClusterCoincidence.Main

noncomputable section
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ClusterCoincidence

/-- Proposition 4.1: all twelve actual clusters in the cancellation example are nonempty. -/
theorem cancellation_valid : Valid cancellationFamily := by
  unfold Valid
  decide +kernel

theorem cancellation_singletons (x : Fin 4) : {x} ∈ cancellationFamily := by
  fin_cases x <;> decide +kernel

/-- The rational table satisfies the literal maximal-child recurrence. -/
theorem cancellation_recurrenceQ : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRowQ C x = ((if x ∈ clean cancellationFamily C then (1 : ℚ) else 0) +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRowQ D.1 x) /
        arity cancellationFamily C := by
  decide +kernel

theorem cancellation_recurrence : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRow C x = (indicator (clean cancellationFamily C) x +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRow D.1 x) /
        arity cancellationFamily C := by
  intro C hC x
  simp only [cancellationRow, indicator]
  simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero, apply_ite (fun z : ℚ => (z : ℝ))] using!
    congrArg (fun z : ℚ => (z : ℝ)) (cancellation_recurrenceQ C hC x)

theorem cancellation_coefficients (C : Finset (Fin 4)) (hC : C ∈ cancellationFamily)
    (x : Fin 4) : esCoeff cancellationFamily C x = cancellationRow C x :=
  by exact esCoeff_unique cancellationFamily cancellationRow cancellation_recurrence C hC x

/-- Proposition 4.1: a strictly positive weighting has equal scores despite local imbalance. -/
theorem cancellation_scores (x : Fin 4) :
    FP cancellationFamily (fun _ => 1) x = 3 ∧
    ES cancellationFamily (fun _ => 1) x = 3 := by
  constructor
  · have hq : (∑ C ∈ cancellationFamily,
        (if x ∈ C then (1 : ℚ) else 0) / C.card) = 3 := by
      fin_cases x <;> decide +kernel
    simp only [FP, score, uniformCoeff, indicator, one_mul]
    simpa [apply_ite (fun z : ℚ => (z : ℝ))] using! congrArg (fun z : ℚ => (z : ℝ)) hq
  · calc
      ES cancellationFamily (fun _ => 1) x =
          score cancellationFamily cancellationRow (fun _ => 1) x := by
        unfold ES score
        apply Finset.sum_congr rfl
        intro C hC
        rw [cancellation_coefficients C hC x]
      _ = 3 := by
        have hq : (∑ C ∈ cancellationFamily, cancellationRowQ C x) = 3 := by
          fin_cases x <;> decide +kernel
        simp only [score, cancellationRow, one_mul]
        simpa [apply_ite (fun z : ℚ => (z : ℝ))] using! congrArg (fun z : ℚ => (z : ℝ)) hq

theorem cancellation_not_balanced : ¬ Balanced cancellationFamily := by
  intro hb
  have h := coefficients_of_balanced cancellation_valid hb {0, 1, 2} (by decide) 1
  rw [cancellation_coefficients _ (by decide) 1] at h
  norm_num [cancellationRow, cancellationRowQ, indicator, uniformCoeff] at h

end ClusterCoincidence
