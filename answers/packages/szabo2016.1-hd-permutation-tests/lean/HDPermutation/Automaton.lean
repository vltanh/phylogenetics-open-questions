module

public import HDPermutation.Defs

@[expose] public section

open scoped Classical

namespace HDPermutation

/-- Complete invariant for the three-state automaton. -/
theorem run_spec (q : Memory) (xs : List Letter) :
    run q xs = .seen ↔ q = .seen ∨
      (q = .pending ∧ (degap xs).head? = some .d) ∨ HasHD (degap xs) := by
  induction xs generalizing q with
  | nil => cases q <;> simp [run, degap, HasHD]
  | cons x xs ih =>
      cases q <;> cases x <;>
        simp [run, step, degap, HasHD, ih, or_assoc]

theorem automaton_correct (xs : List Letter) :
    run .clear xs = .seen ↔ HasHD (degap xs) := by
  simpa using run_spec .clear xs

theorem run_seen (xs : List Letter) : run .seen xs = .seen := by
  exact (run_spec .seen xs).2 (Or.inl rfl)

theorem gap_transparent (q : Memory) (xs : List Letter) :
    run q (.gap :: xs) = run q xs := by
  cases q <;> rfl

theorem run_append (q : Memory) (xs ys : List Letter) :
    run q (xs ++ ys) = run (run q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simpa [run] using ih (step q x)

theorem memory_card : Fintype.card Memory = 3 := by decide

theorem column_memory_card (r : ℕ) :
    Fintype.card (Fin r → Memory) = 3 ^ r := by
  simp [Fintype.card_fun, memory_card]

theorem column_type_card (r : ℕ) :
    Fintype.card (Fin r → Letter) = 4 ^ r := by
  have h : Fintype.card Letter = 4 := by decide
  simp [Fintype.card_fun, h]

end HDPermutation
