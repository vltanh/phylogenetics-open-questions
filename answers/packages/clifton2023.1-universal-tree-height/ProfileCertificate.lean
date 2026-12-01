module
public import ObstructionCheck
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight.ProfileCertificate
open LeafGrowth
open Obstruction (Entry sub join)

structure ChildRule (w:ℕ) where
  i : Fin w
  l : Fin w
  r : Fin w
  deriving DecidableEq

/-- A finite family closed under taking daughters, with upper and forbidden
profile tables. Index zero represents the leaf. -/
structure Data (w:ℕ) [NeZero w] where
  pat : Fin w → Tree
  rules : List (ChildRule w)
  smallFront : ℕ → List Entry
  forb : ℕ → List ℕ
  zero_leaf : pat 0=.leaf
  rows_correct : ∀r∈rules, pat r.i=.node (pat r.l) (pat r.r)
  index_covered : ∀i:Fin w,i=0 ∨ ∃r∈rules,r.i=i

variable {w:ℕ} [NeZero w] (C : Data w)

def projected (x : Entry) : Bool := C.rules.all fun r =>
  (!x.d.testBit r.l || x.a.testBit r.i) && (!x.d.testBit r.r || x.b.testBit r.i)

def little (a b : Nat) := (C.smallFront a).all fun x => (C.smallFront b).all fun y =>
  (C.smallFront (a+b)).any fun z => sub (join x y) z.d

def forbidSmall (n : Nat) := (C.forb n).all fun t => (C.smallFront n).all fun x => !(sub t x.d)

/-- An unresolved choice of two distinct necessary shapes can be ignored.
The retained singleton requirements alone refute every checked root split. -/
def must (x : Entry) (r : ChildRule w) : Option (Fin w) :=
  if x.d.testBit r.i then none
  else if x.a.testBit r.i then
    if x.b.testBit r.i then (if r.r=r.l then some r.r else none) else some r.r
  else if x.b.testBit r.i then some r.l else some r.i

def forced (x : Entry) : List (ChildRule w) → ℕ
  | [] => 0
  | r::rs => match must x r with
    | none => forced x rs
    | some i => forced x rs ||| 2^i.val

def blocks (a b : Nat) : Bool := (C.forb (a+b)).all fun t =>
  let req := C.rules.filter fun r => t.testBit r.i
  (C.smallFront a).all fun x => (C.forb b).any fun low => sub low (forced x req)

def layer (n : Nat) := if n≤14 then
  (C.smallFront n).all (projected C) && forbidSmall C n &&
  (List.range (n/2+1)).all (fun a => a==0 || little C a (n-a))
  else (List.range (n/2+1)).all (fun a => a==0 || blocks C a (n-a))

end UniversalHeight.ProfileCertificate
