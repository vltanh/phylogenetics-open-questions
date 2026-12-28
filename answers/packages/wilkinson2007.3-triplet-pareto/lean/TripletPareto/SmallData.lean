module

public import TripletPareto.Defs

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

def overlap (s t : Tree) :=
  (validTriples.map fun q => if Displays s q ∧ Displays t q then 1 else 0).sum

def agreement (P : List Tree) (t : Tree) := (P.map fun s => overlap s t).sum

def completeTree (M : Mask) (t : Tree) := Valid t ∧ leaves t = M

def preserves (M : Mask) (t : Tree) := completeTree M t ∧ Displays t (0,1,2)

def resolution : List Triple → (Triple → Bool) → Nat
  | [],_ => 0
  | q :: qs,f => (if f q then 1 else 0) + 2 * resolution qs f

def patternOf (t : Tree) := resolution validTriples (fun q => decide (Displays t q))

def balanced (a b x y z : Taxon) : Tree :=
  .fork (.fork (.fork (.leaf a) (.leaf x)) (.fork (.leaf 2) (.leaf y)))
    (.fork (.leaf b) (.leaf z))

def outsidePerms : List Triple :=
  [(3,4,5),(3,5,4),(4,3,5),(4,5,3),(5,3,4),(5,4,3)]

def balancedPatterns : List Nat :=
  outsidePerms.flatMap fun p =>
    [patternOf (balanced 0 1 p.1 p.2.1 p.2.2), patternOf (balanced 1 0 p.1 p.2.1 p.2.2)]

def smallMasks : List Mask := [7,15,31,63]

end
end TripletPareto
