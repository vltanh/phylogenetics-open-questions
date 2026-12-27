module

public import OutgroupRestriction.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction
open Finset

def parents (E : Arcs) (v : ℕ) : Finset ℕ :=
  (E.filter fun e => e.2 = v).image Prod.fst

def children (E : Arcs) (v : ℕ) : Finset ℕ :=
  (E.filter fun e => e.1 = v).image Prod.snd

def removeVertex (E : Arcs) (v : ℕ) : Arcs :=
  E.filter fun e => e.1 ≠ v ∧ e.2 ≠ v

/-- Prune an unlabelled dead end or suppress a subdivision, coalescing arcs. -/
def reduceAt (E : Arcs) (v : ℕ) : Arcs :=
  if children E v = ∅ then removeVertex E v
  else if (parents E v).card = 1 ∧ (children E v).card = 1 then
    removeVertex E v ∪ (parents E v ×ˢ children E v)
  else E

abbrev Binary (E : Arcs) (X : Finset ℕ) : Prop :=
  (children E 0).card = 2 ∧ parents E 0 = ∅ ∧ X ⊆ E.image Prod.snd ∧
  ∀ v ∈ (E.image Prod.fst ∪ E.image Prod.snd).erase 0,
    if v ∈ X then (parents E v).card = 1 ∧ children E v = ∅
    else ((parents E v).card = 1 ∧ (children E v).card = 2) ∨
         ((parents E v).card = 2 ∧ (children E v).card = 1)

abbrev Increasing (E : Arcs) := ∀ e ∈ E, e.1 < e.2

/-- All leaves are directly below reticulations. -/
abbrev PendantRetics (E : Arcs) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∃ r ∈ reticulations E, (r,x) ∈ E

def lossInput : Arcs :=
  {(0,1),(0,2),(2,3),(2,5),(3,4),(3,7),(4,5),(4,6),(5,6),(6,10),(10,8),(10,9)}

def treeInput : Arcs := {(0,1),(0,3),(3,7),(3,10),(10,8),(10,9)}

def pairedBlobs : Arcs :=
  {(0,1),(0,2),(1,3),(1,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,8),
   (2,9),(2,10),(9,11),(9,12),(10,11),(10,12),(11,13),(12,14)}

def simpleBlob : Arcs :=
  {(0,1),(0,2),(1,3),(2,4),(3,5),(3,6),(4,5),(4,6),(1,7),(2,7),(5,8),(6,9),(7,10)}

/-- Root 0, upper leaf 2, bottom leaves 10 through 12 and outgroup 13. -/
def reversal (b : Bool) : Arcs :=
  {(0,1),(1,2),(3,4),(5,6),(3,7),(6,7),(4,8),(6,8),(4,9),(5,9),
   (7,10),(8,11),(9,12)} ∪ if b then {(0,5),(1,3)} else {(0,3),(1,5)}

def flipLabels : Finset ℕ := {2,10,11,12}

def markedFlip (b : Bool) : Arcs := insert (0,13) (reversal b)

def Adj (E : Arcs) (x y : ℕ) := (x,y) ∈ E ∨ (y,x) ∈ E

def PreservesAdj (E F : Arcs) (f : ℕ → ℕ) :=
  ∀ u v, Adj E u v → Adj F (f u) (f v)

/-- The ordinary deletion schedules specify the vertices tested for pruning
or unary suppression. -/
def flipCard (b : Bool) (x : ℕ) : Arcs :=
  let schedule := if x = 2 then [1]
    else if x = 10 then [7,3,6]
    else if x = 11 then [8,4,6] else [9,4,5]
  schedule.foldl reduceAt (removeVertex (reversal b) x)

def flipMap (x : ℕ) : Equiv.Perm ℕ :=
  if x = 2 then Equiv.refl ℕ
  else if x = 10 then Equiv.swap 4 5
  else if x = 11 then Equiv.swap 3 5 else Equiv.swap 3 6

def relabel (f : Equiv.Perm ℕ) (E : Arcs) := E.image (fun e => (f e.1, f e.2))

/-- After omitting the outgroup the two children of root 0 are joined. Both
are tree vertices. The pair records the undirected edge in sorted order. -/
def omitMark (b : Bool) : Arcs × Arcs :=
  let E := reversal b
  let R := reticulations E
  let arcs := E.filter fun e => e.2 ∈ R
  let edges := (removeVertex E 0).filter fun e => e.2 ∉ R
  let join := ((children E 0 ×ˢ children E 0).filter fun e => e.1 < e.2)
  (arcs, edges ∪ join)

end OutgroupRestriction
