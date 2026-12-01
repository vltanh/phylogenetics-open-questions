module
public import PhaseObstructions.Defs

public noncomputable section
namespace PhaseObstructions

theorem forced_criterion {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) :
    clean rooted A U P ↔ ∃ Q, respects A U P Q ∧ fitsPhase rooted A U Q := by
  sorry

theorem small_conflict {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) (h : ¬ clean rooted A U P) :
    ∃ W, conflict rooted A U P W := by
  sorry

theorem plan_count {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} (A : Matrix R m) :
    (plans A).card = 2 ^ freeBits A := by
  sorry

theorem budget_algorithm {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (rooted : Bool) (A : Matrix R m) (k : ℕ) :
    (∃ P ∈ plans A, search rooted A P k Finset.univ) ↔
      ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (Finset.univ \ D) := by
  sorry

theorem graph_restriction {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) :
    fits rooted (graphMatrix v) E ↔ twoColourable E := by
  sorry

theorem graph_repair {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) (k : ℕ) :
    (∃ D ⊆ E, Finset.card D ≤ k ∧ fits rooted (graphMatrix v) (E \ D)) ↔
      ∃ D ⊆ E, Finset.card D ≤ k ∧ twoColourable (E \ D) := by
  constructor <;> rintro ⟨D, hD, hk, hfit⟩
  · exact ⟨D, hD, hk, (graph_restriction rooted _ (fun e he => h e (Finset.mem_sdiff.mp he).1)).mp hfit⟩
  · exact ⟨D, hD, hk, (graph_restriction rooted _ (fun e he => h e (Finset.mem_sdiff.mp he).1)).mpr hfit⟩

end PhaseObstructions
