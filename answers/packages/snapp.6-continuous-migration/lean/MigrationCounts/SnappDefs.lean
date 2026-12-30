module

public import MigrationCounts.MutationDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

def pairs (g r : ℕ) : Counts Unit := fun i => if i.2 then r else g

def ways (g r : ℕ) : ℝ := (g+r).choose r

def alleleCounts (f : Payoff Unit) (g r : ℕ) := ways g r * f (pairs g r)

def branch (u v c : ℝ) (p : ℕ → ℕ → ℝ) (g r : ℕ) : ℝ :=
  (if g = 0 then 0 else (r+1 : ℝ) * u * p (g-1) (r+1)) +
  (if r = 0 then 0 else (g+1 : ℝ) * v * p (g+1) (r-1)) +
  (g+r : ℝ) * ((g-1 : ℕ) : ℝ) * c / 2 * p (g-1) r +
  (g+r : ℝ) * ((r-1 : ℕ) : ℝ) * c / 2 * p g (r-1) -
  ((g+r : ℝ) * (g+r-1 : ℝ) * c / 2 + g * v + r * u) * p g r

def daughters (a b g r : ℕ) : Counts Bool :=
  fun i => if i.1 then (if i.2 then b else a) else (if i.2 then r else g)

end MigrationCounts
