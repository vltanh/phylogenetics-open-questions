module
public import PhaseObstructions.Main
public noncomputable section
namespace PhaseObstructionsChallenge
open PhaseObstructions
open scoped BigOperators

theorem forced_criterion {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) :
    clean rooted A U P ↔ ∃ Q, respects A U P Q ∧ fitsPhase rooted A U Q :=
  PhaseObstructions.forced_criterion rooted A U P

theorem small_conflict {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) (h : ¬ clean rooted A U P) :
    ∃ W, conflict rooted A U P W :=
  PhaseObstructions.small_conflict rooted A U P h

theorem plan_count {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} (A : Matrix R m) :
    (plans A).card = 2 ^ freeBits A :=
  PhaseObstructions.plan_count A

theorem budget_algorithm {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (rooted : Bool) (A : Matrix R m) (k : ℕ) :
    (∃ P ∈ plans A, search rooted A P k Finset.univ) ↔
      ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (Finset.univ \ D) :=
  PhaseObstructions.budget_algorithm rooted A k

theorem graph_restriction {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) :
    fits rooted (graphMatrix v) E ↔ twoColourable E :=
  PhaseObstructions.graph_restriction rooted E h

theorem graph_repair {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) (k : ℕ) :
    (∃ D ⊆ E, Finset.card D ≤ k ∧ fits rooted (graphMatrix v) (E \ D)) ↔
      ∃ D ⊆ E, Finset.card D ≤ k ∧ twoColourable (E \ D) :=
  PhaseObstructions.graph_repair rooted E h k

theorem solve_equations {R : Type} {m : ℕ} (rooted : Bool) (A : Matrix R m) (U : Finset R) :
    fits rooted A U ↔ equations rooted A U :=
  PhaseObstructions.solve_equations rooted A U

theorem overlap_criterion {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h) :
    fits rooted A U ↔ localFit rooted A U (max 4 (3*h)) :=
  PhaseObstructions.overlap_criterion rooted A U c hs hb

theorem minimal_bound {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U W : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h)
    (hw : W ⊆ U) (bad : minimalBad rooted A W) : W.card ≤ max 4 (3*h) :=
  PhaseObstructions.minimal_bound rooted A U W c hs hb hw bad

theorem row_budget {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (k : ℕ) :
    rowSearch rooted A k U ↔ ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (U \ D) :=
  PhaseObstructions.row_budget rooted A U k

end PhaseObstructionsChallenge
