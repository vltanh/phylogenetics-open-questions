module

public import Mathlib

@[expose] public section

namespace TailTier

def repairBound (pairs : ℕ) : ℕ := pairs + 1

def rootedTailBound (taxa retics : ℕ) : ℕ := 3 * (taxa + 2 * retics)

def projectedUpperBound (taxa retics : ℕ) : ℕ :=
  2 * repairBound retics + rootedTailBound taxa retics

/-- Vertices reachable by at most the indicated number of projected transfers. -/
def ball {G : Type*} [DecidableEq G] (neighbors : G → Finset G)
    (start : G) : ℕ → Finset G
  | 0 => {start}
  | radius + 1 => (ball neighbors start radius).biUnion (fun v => insert v (neighbors v))

/-- Each transition is represented by a pair of consecutive defect counts. -/
def boundedChanges (defect : ℕ → ℤ) (length : ℕ) (delta : ℤ) : Prop :=
  ∀ i < length, |defect (i + 1) - defect i| ≤ delta

end TailTier
