module

public import QuartetSensitivity.Results

public section

namespace QuartetSensitivityChallenge

open QuartetSensitivity

/-- Translating every score in a class preserves its maximizing multiplicity. -/
theorem translated_optimum (ts : List Tree) (s : Tree → ℤ) (d : ℤ) :
    optimum ts (fun t => s t + d) = times (optimum ts s) (observe d) := by
  exact QuartetSensitivity.translated_optimum ts s d

/-- Three classes with constant shifts determine the optimum after perturbation. -/
theorem optimum_of_three_translations (ts xs ys zs : List Tree) (s t : Tree → ℤ)
    (a b c : ℤ) (hp : ts.Perm (xs ++ ys ++ zs))
    (hx : ∀ x ∈ xs, t x = s x + a) (hy : ∀ y ∈ ys, t y = s y + b)
    (hz : ∀ z ∈ zs, t z = s z + c) :
    optimum ts t =
      plus (plus (times (optimum xs s) (observe a)) (times (optimum ys s) (observe b)))
        (times (optimum zs s) (observe c)) := by
  exact QuartetSensitivity.optimum_of_three_translations ts xs ys zs s t a b c hp hx hy hz

/-- A marked collection representing each tree twice doubles the score and multiplicity. -/
theorem optimum_of_two_marks (ts marked : List Tree) (s : Tree → ℤ)
    (hp : marked.Perm (ts ++ ts)) :
    optimum marked (fun t => 2 * s t) =
      (optimum ts s).map (fun p => (2 * p.1, 2 * p.2)) := by
  exact QuartetSensitivity.optimum_of_two_marks ts marked s hp

end QuartetSensitivityChallenge
