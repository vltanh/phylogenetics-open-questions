module
public import ReversalMedian.Compression
public section
namespace ReversalMedianChallenge
open ReversalMedian

/-- Theorem 1. -/
theorem project_step (keep : ℕ → Bool) {x y : Word} (h : Step x y) :
    Step (project keep x) (project keep y) := by
  exact ReversalMedian.project_step keep h

/-- Theorem 1. -/
theorem expand_step (block : ℤ → Word) (signs : ∀ x, block (-x) = invert (block x))
    {x y : Word} (h : Step x y) : Step (expand block x) (expand block y) := by
  exact ReversalMedian.expand_step block signs h

/-- Theorem 1. -/
theorem retract_budget (keep : ℕ → Bool) (block : ℤ → Word)
    (signs : ∀ x, block (-x) = invert (block x)) (xs : List Word)
    (fixed : ∀ x ∈ xs, expand block (project keep x) = x) (d : ℕ) :
    Feasible xs d ↔ Feasible (xs.map (project keep)) d := by
  exact ReversalMedian.retract_budget keep block signs xs fixed d

/-- Theorem 2. -/
theorem step_breaks {x y : Word} (p : Step x y) : (edges x \ edges y).card ≤ 2 := by
  exact ReversalMedian.step_breaks p

/-- Theorem 2. -/
theorem path_breaks {c : ℕ} {x y : Word} (p : Path c x y) :
    (edges x \ edges y).card ≤ 2*c ∧ (edges y \ edges x).card ≤ 2*c := by
  exact ReversalMedian.path_breaks p

/-- Theorem 3. -/
theorem reference_breaks (x : Word) (xs : List Word) (d : ℕ)
    (p : Feasible (x::xs) d) : (missing (edges x) xs).card ≤ 2*d := by
  exact ReversalMedian.reference_breaks x xs d p

/-- Theorem 4. -/
theorem many_inputs {m : Word} {xs : List Word} {c d : ℕ} (p : Star m xs c)
    (hc : c ≤ d) (hk : d < xs.length) : m ∈ xs := by
  exact ReversalMedian.many_inputs p hc hk

/-- Theorem 4. -/
theorem medoid_budget {k : ℕ} (hk : 0 < k) (cost : Fin k → ℕ)
    (pair : Fin k → Fin k → ℕ) (triangle : ∀ i j, pair i j ≤ cost i + cost j)
    (d : ℕ) (budget : ∑ i, cost i ≤ d) : ∃ i, ∑ j, pair i j ≤ 2*d := by
  exact ReversalMedian.medoid_budget hk cost pair triangle d budget

end ReversalMedianChallenge
