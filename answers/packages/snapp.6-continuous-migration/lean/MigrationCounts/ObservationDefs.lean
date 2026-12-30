module

public import MigrationCounts.CalendarDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D L : Type*} [DecidableEq D] [DecidableEq L]

def cell (c : L → D) (s : Finset L) (d : D) := s.filter fun l => c l = d

def profile (c : L → D) (s t : Finset L) : Counts D :=
  fun i => ((cell c s i.1).filter fun l => decide (l ∈ t) = i.2).card

def Compatible (c : L → D) (s : Finset L) (x : Counts D) :=
  ∀ d, x (d,false) + x (d,true) = (cell c s d).card

abbrev Allocations (c : L → D) (s : Finset L) (x : Counts D) :=
  ∀ d : D, ↥((cell c s d).powersetCard (x (d,true)))

variable [Fintype D]

def combine (c : L → D) (s : Finset L) (x : Counts D) (a : Allocations c s x) :=
  univ.biUnion fun d => (a d).val

def event (c : L → D) (s : Finset L) (x : Counts D) :=
  s.powerset.filter fun t => profile c s t = x

def multiplicity (x : Counts D) : ℕ :=
  ∏ d, (x (d,false) + x (d,true)).choose (x (d,true))

def readout (f : Payoff D) (x : Counts D) : ℝ := multiplicity x * f x

def clipped (u : Payoff D) (x : Counts D) := min 1 (readout u x)

end MigrationCounts
