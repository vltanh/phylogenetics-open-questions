module

public import LikelihoodBudget.Main

@[expose] public section

open scoped BigOperators

namespace LikelihoodBudgetChallenge

open LikelihoodBudget

/-- Theorem 1: local charges equal directed homology errors. -/
theorem pair_charge_exact {s : ℕ} (lengths : Prefix s) (R A : Path s)
    (hR : validFrom lengths (start s) R) (hA : validFrom lengths (start s) A) :
    spent (pairSet (start s) R) (start s) A =
      ((pairSet (start s) R \ pairSet (start s) A).card,
        (pairSet (start s) A \ pairSet (start s) R).card) := by
  exact LikelihoodBudget.pair_charge_exact lengths R A hR hA

/-- Theorem 1: the prefix recurrence has a feasible maximizing witness. -/
theorem exact_budget {s : ℕ} (lengths : Prefix s) (R : Path s)
    (hR : validFrom lengths (start s) R) (b f : ℕ) (score : Prefix s → Mask s → ℝ)
    (hscore : ∀ p S, 0 ≤ score p S) :
    let M := optimal lengths (pairSet (start s) R) score (∑ i, lengths i) (start s) b f
    (∃ A, feasible lengths R b f A ∧ ratio score (start s) A = M) ∧
      ∀ A, feasible lengths R b f A → ratio score (start s) A ≤ M := by
  exact LikelihoodBudget.exact_budget lengths R hR b f score hscore

/-- Theorem 2: a columnwise envelope bounds the common-fit comparison. -/
theorem envelope_bound {s : ℕ} (lengths : Prefix s) (R A : Path s)
    (hR : validFrom lengths (start s) R) (b f : ℕ) (hA : feasible lengths R b f A)
    (w upper : Prefix s → Mask s → ℝ)
    (dominated : ∀ p S, 0 ≤ w p S ∧ w p S ≤ upper p S) :
    ratio w (start s) A ≤
      optimal lengths (pairSet (start s) R) upper (∑ i, lengths i) (start s) b f := by
  exact LikelihoodBudget.envelope_bound lengths R A hR b f hA w upper dominated

/-- Theorem 3: the fixed-rate example has exact budgets seven and eight. -/
theorem fixed_threshold (p : Fin 4) (hp : p = 2 ∨ p = 3) :
    let M := fun b => optimal toyLengths (pairSet (start 4) toyReference)
      (scoreFor p (fun _ => 1/2) (fun _ => 1/2)) 8 (start 4) b 24
    (∀ b, b < 7 → M b < 1) ∧ M 7 = 1 ∧ M 8 = 31/11 := by
  exact LikelihoodBudget.fixed_threshold p hp

/-- Theorem 3: through five pair losses both rival profiles lose to an interior target fit. -/
theorem profiled_robust (A : Path 4) (hA : feasible toyLengths toyReference 5 24 A)
    (p : Fin 4) (hp : p = 2 ∨ p = 3) (q : Fin 5 → ℝ) (hq : cube q) :
    toyLikelihood p q A ≤ (8388608/11057867) * toyLikelihood 1 fittedTarget A := by
  exact LikelihoodBudget.profiled_robust A hA p hp q hq

/-- Theorem 3: after six losses every topology reaches the same profile. -/
theorem profiled_tie :
    feasible toyLengths toyReference 6 24 toyTie ∧
    (pairSet (start 4) toyReference \ pairSet (start 4) toyTie).card = 6 ∧
    ∀ p : Fin 4, p ≠ 0 →
      (∀ q, cube q → toyLikelihood p q toyTie ≤ 1/1024) ∧
      ∃ q, cube q ∧ toyLikelihood p q toyTie = 1/1024 := by
  exact LikelihoodBudget.profiled_tie

/-- Theorem 3: after eight losses one rival strictly defeats both other profiles. -/
theorem profiled_flip :
    feasible toyLengths toyReference 8 24 toyFlip ∧
    (pairSet (start 4) toyReference \ pairSet (start 4) toyFlip).card = 8 ∧
    ∃ r : Fin 5 → ℝ, (∀ e, r e ∈ Set.Ioo 0 1) ∧
      ∀ p : Fin 4, (p = 1 ∨ p = 3) → ∀ q, cube q →
        toyLikelihood p q toyFlip < toyLikelihood 2 r toyFlip := by
  exact LikelihoodBudget.profiled_flip

end LikelihoodBudgetChallenge
