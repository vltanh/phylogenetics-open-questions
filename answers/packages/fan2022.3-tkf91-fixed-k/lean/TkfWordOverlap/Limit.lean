module

public import TkfWordOverlap.Core

@[expose] public section

open scoped BigOperators Classical

namespace TkfWordOverlap

variable {A I : Type} {h : ℕ}

noncomputable def observedDivergence [Fintype A] [DecidableEq A]
    (obs : Observation A I (h + 1)) (i : I) (vertex : Fin h → A) : ℤ :=
  (∑ w : Fin (h + 1) → A,
    if Fin.init w = vertex then ((obs i).2 w : ℤ) else 0) -
  (∑ w : Fin (h + 1) → A,
    if Fin.tail w = vertex then ((obs i).2 w : ℤ) else 0)

noncomputable def projectedMultinomialMass (d J : ℕ) (z : Fin d → ℤ) : ℝ :=
  ((Finset.univ.filter (fun outcomes : Fin J → Fin (d + 1) =>
    ∀ j : Fin d, ((Finset.univ.filter (fun i : Fin J => outcomes i = j.succ)).card : ℤ) = z j)).card : ℝ)
    / ((d : ℝ) + 1) ^ J

end TkfWordOverlap
