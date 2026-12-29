module

public import TripletPareto.SmallCodes

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

abbrev Mixture := List (Nat × Nat)
abbrev Comparison := Nat × Mixture

def ballots (M : Mask) := (patterns M).filter fun w => w.testBit 0
def challengers (M : Mask) := (patterns M).filter fun w => !(w.testBit 0)

def radix : Nat := 16777216

def pack (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + radix * pack f xs

def entry (i w : Nat) := if w.testBit i then 1 else 0

def overlapBits (v w : Nat) := ((List.range 60).map fun i => entry i v * entry i w).sum

def column (G : List Nat) (i : Nat) := pack (entry i) G

def packedScore (G : List Nat) (w : Nat) :=
  ((List.range 60).map fun i => column G i * entry i w).sum

def digitsLE : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,x,y => decide (x % radix ≤ y % radix) && digitsLE n (x / radix) (y / radix)

def blend (L : Mixture) (f : Nat → Nat) := (L.map fun z => z.2 * f z.1).sum

def mass (L : Mixture) := blend L (fun _ => 1)

def margin (M : Mask) (w : Nat) := if M = 63 ∧ w ∈ balancedPatterns then 0 else 1

def checkedMix (M : Mask) (w : Nat) (L : Mixture) : Bool :=
  let G := ballots M
  decide (mass L > 0 ∧ mass L * 60 + 1 < radix) &&
  (L.all fun z => G.contains z.1) &&
  digitsLE G.length (mass L * packedScore G w + pack (fun _ => margin M w) G)
    (blend L (packedScore G))

def allChecked (M : Mask) (xs : List Comparison) : Bool :=
  xs.all fun c => checkedMix M c.1 c.2

def profilePoints (P : List Tree) (w : Nat) :=
  (P.map fun s => overlapBits (patternOf s) w).sum

end
end TripletPareto
