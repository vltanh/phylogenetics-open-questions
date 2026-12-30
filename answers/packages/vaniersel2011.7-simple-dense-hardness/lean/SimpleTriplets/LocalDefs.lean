module

public import SimpleTriplets.LinkDefs
import all SimpleTriplets.Defs

@[expose] public section

namespace SimpleTriplets
open Finset

/-- Bit 4i+j means that deleting label i gives outgroup j. -/
def quartetWord (a b c d : ℕ) : ℕ :=
  (1 <<< a) ||| (1 <<< (4+b)) ||| (1 <<< (8+c)) ||| (1 <<< (12+d))

def binaryWords : Finset ℕ :=
  {quartetWord 1 0 0 0,
   quartetWord 2 0 0 0,
   quartetWord 3 0 0 0,
   quartetWord 1 0 1 1,
   quartetWord 1 2 1 1,
   quartetWord 1 3 1 1,
   quartetWord 2 2 0 2,
   quartetWord 2 2 1 2,
   quartetWord 2 2 3 2,
   quartetWord 3 3 3 0,
   quartetWord 3 3 3 1,
   quartetWord 3 3 3 2,
   quartetWord 1 0 3 2,
   quartetWord 2 3 0 1,
   quartetWord 3 2 1 0}

def orderedWords :=
  (binaryWords ×ˢ binaryWords).filter (fun w => w.1 ≤ w.2)

def overlay (p : ℕ × ℕ) := p.1 ||| p.2

end SimpleTriplets
