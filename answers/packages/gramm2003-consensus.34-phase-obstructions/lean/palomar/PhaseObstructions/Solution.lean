module
public import PhaseObstructions.Main
public noncomputable section
namespace PhaseObstructionsChallenge
open PhaseObstructions Filter Topology
open scoped BigOperators

theorem forced_criterion {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) :
    clean rooted A U P ↔ ∃ Q, respects A U P Q ∧ fitsPhase rooted A U Q := by
  apply PhaseObstructions.forced_criterion <;> assumption

theorem small_conflict {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) (h : ¬ clean rooted A U P) :
    ∃ W, conflict rooted A U P W := by
  apply PhaseObstructions.small_conflict <;> assumption

theorem plan_count {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} (A : Matrix R m) :
    (plans A).card = 2 ^ freeBits A := by
  apply PhaseObstructions.plan_count <;> assumption

theorem budget_algorithm {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (rooted : Bool) (A : Matrix R m) (k : ℕ) :
    (∃ P ∈ plans A, search rooted A P k Finset.univ) ↔
      ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (Finset.univ \ D) := by
  apply PhaseObstructions.budget_algorithm <;> assumption

theorem graph_restriction {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) :
    fits rooted (graphMatrix v) E ↔ twoColourable E := by
  apply PhaseObstructions.graph_restriction <;> assumption

theorem graph_repair {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) (k : ℕ) :
    (∃ D ⊆ E, Finset.card D ≤ k ∧ fits rooted (graphMatrix v) (E \ D)) ↔
      ∃ D ⊆ E, Finset.card D ≤ k ∧ twoColourable (E \ D) := by
  apply PhaseObstructions.graph_repair <;> assumption
end PhaseObstructionsChallenge
