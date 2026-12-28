module

public import CommonSupport.Branching

@[expose] public section


namespace CommonSupport

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- The finite criterion stated directly for the actual boundary probabilities. -/
theorem finite_channel_criterion (M : A → A → NNReal) :
    (∃ n, ∀ (a a' : A) (t : Boundary A B n),
      0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t) ↔
    ∀ a a' : A, (a, {a'}) ∉ exclusions (B := B) (fun i j => 0 < M i j)
      (heightBound (A := A)) := by
  simp only [common_probability_iff]
  exact (eventual_common_iff (B := B) (fun i j => 0 < M i j)).trans
    (common_iff_no_singleton (B := B) (fun i j => 0 < M i j) (heightBound (A := A)))

/-- Finite certificates characterize failure directly for the boundary laws. -/
theorem matrix_obstruction (M : A → A → NNReal) :
    (¬ ∃ n, ∀ (a a' : A) (t : Boundary A B n),
      0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t) ↔
    ∃ E : Finset (A × Finset A),
      BlockingFamily (B := B) (fun i j => 0 < M i j) E := by
  simp only [common_probability_iff, no_eventual_common_iff_blocking]

end CommonSupport
