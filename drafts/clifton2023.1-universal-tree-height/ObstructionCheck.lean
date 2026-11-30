module
public import ObstructionData
@[expose] public section
namespace UniversalHeight.Obstruction
open LeafGrowth

def sub (a b : Nat) := a &&& b == a
def join (x y : Entry) := x.d ||| y.d ||| (x.a &&& y.b) ||| (x.b &&& y.a)
def projected (x : Entry) : Bool := rules.all fun r =>
  (!x.d.testBit r.l || x.a.testBit r.i) && (!x.d.testBit r.r || x.b.testBit r.i)

def little (a b : Nat) := (smallFront a).all fun x => (smallFront b).all fun y =>
  (smallFront (a+b)).any fun z => sub (join x y) z.d

def forbidSmall (n : Nat) := (forb n).all fun t => (smallFront n).all fun x => !(sub t x.d)

/-- Each pair (u,v) means that the larger child contains at least one of
the two shapes. Repeated indices encode a single requirement. -/
def clauses (rs : List Rule) (x : Entry) : List (Ix×Ix) := rs.filterMap fun r =>
  if x.d.testBit r.i then none
  else if x.a.testBit r.i then
    if x.b.testBit r.i then some (r.r,r.l) else some (r.r,r.r)
  else if x.b.testBit r.i then some (r.l,r.l) else some (r.i,r.i)

/-- Retain only clauses with the same requirement on both sides. This
weaker test is already sufficient for all cells of the certificate. -/
def forced : List (Ix×Ix) → Nat
  | [] => 0
  | (a,b)::rest => if a=b then forced rest ||| 2^a.val else forced rest

def blocks (a b : Nat) : Bool := (forb (a+b)).all fun t =>
  let req := rules.filter fun r => t.testBit r.i
  (smallFront a).all fun x => (forb b).any fun low => sub low (forced (clauses req x))

def layer (n : Nat) := if n≤14 then
  (smallFront n).all projected && forbidSmall n &&
  (List.range (n/2+1)).all (fun a => a==0 || little a (n-a))
  else (List.range (n/2+1)).all (fun a => a==0 || blocks a (n-a))

end UniversalHeight.Obstruction
