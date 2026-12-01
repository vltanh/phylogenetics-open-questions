module
public import GallSampler.Defs
@[expose] public noncomputable section
namespace GallSampler

/-- Theorem 1. The coefficient table counts actual leaf-labelled DAG isomorphism classes. -/
theorem counts_networks {A S Q : Counts} (h : recurrence A S Q) (n r b : ℕ) :
    A n r b = classCount n r b := by
  sorry

/-- Theorem 1. The defining recurrences admit a table of nonnegative integers. -/
theorem counts_exist : ∃ A S Q : Counts, recurrence A S Q := by
  sorry

/-- Theorem 2, orientation erasure. A uniform ticket on a finite presentation
type induces uniform output when each output has exactly m ordered presentations. -/
theorem uniform_quotient {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (f : D → C) (m : ℕ) (hm : 0 < m)
    (hf : ∀ c, Nat.card {d : D // f d = c} = m) (c : C) :
    (Nat.card {d : D // f d = c} : ℚ) / Fintype.card D = 1 / (Fintype.card C : ℚ) := by
  sorry

/-- Theorem 2, recursive production law. For a fixed output, each local
branch is weighted by its actual split and child counts. -/
theorem trace_uniform (t : Trace) : t.prob = 1 / (t.count : ℚ) := by
  sorry

/-- Theorem 2, mixed strata. Summing individual probabilities recovers the
chosen rational law on the occupied (reticulation, reticulate-binet) cells. -/
theorem stratum_mass {A S Q : Counts} (h : recurrence A S Q) (n : ℕ)
    (weight : ℕ × ℕ → ℕ) (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ)
    (hs : s ∈ support) (hw : ∀ t ∈ support, 0 < weight t ∧ 0 < A n t.1 t.2) :
    (classCount n s.1 s.2 : ℚ) * pointMass A n weight support s =
      (weight s : ℚ) / (∑ t ∈ support, weight t : ℕ) := by
  sorry

end GallSampler
