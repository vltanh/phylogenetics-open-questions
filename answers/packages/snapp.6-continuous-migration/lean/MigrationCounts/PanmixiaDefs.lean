module

public import MigrationCounts.Defs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D]

def rising (a c : ℝ) (k : ℕ) := ∏ j ∈ range k, (a + c / 2 * j)

def betaRow (R : Rates D) (x : Counts D) (d : D) :=
  rising (R.reset (d,false)) (R.coal d) (x (d,false)) *
  rising (R.reset (d,true)) (R.coal d) (x (d,true)) /
  rising (R.reset (d,false) + R.reset (d,true)) (R.coal d) (x (d,false) + x (d,true))

def isolated (R : Rates D) (x : Counts D) := ∏ d, betaRow R x d

end MigrationCounts
