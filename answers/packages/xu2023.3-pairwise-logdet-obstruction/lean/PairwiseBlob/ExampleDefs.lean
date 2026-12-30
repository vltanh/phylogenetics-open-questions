module

public import PairwiseBlob.TrekDefs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace PairwiseBlob.Example

open Network Finset

abbrev Node := Fin 11
abbrev Taxon := Fin 4
abbrev Row := Node × ℕ × ℕ
abbrev Menu := Node → List Row
abbrev Table := List (ℕ × ℕ)

def leaf (a : Taxon) : Node := ⟨7+a.val, by omega⟩

/-- A row lists parent, length and inheritance numerator in tenths. -/
def star : Menu :=
  ![[], [(0,1,10)], [(1,1,10)], [(1,1,10)], [(3,1,5),(2,1,5)],
    [(4,1,10)], [(5,1,8),(0,1,2)], [(3,1,10)], [(5,3,10)], [(2,1,10)], [(6,4,10)]]

def resolved : Menu :=
  ![[], [(0,2,10)], [(1,1,10)], [(2,1,10)], [(3,3,5),(1,1,5)],
    [(2,1,10)], [(3,3,6),(0,3,4)], [(5,2,10)], [(4,1,10)], [(5,2,10)], [(6,1,10)]]

def parents (M : Menu) (v : Node) := (M v).map Prod.fst
def children (M : Menu) (u : Node) := univ.filter fun v => u ∈ parents M v
def incoming (M : Menu) (u v : Node) : ℕ :=
  ((M v).map (fun r => if u = r.1 then r.2.1 else 0)).sum

noncomputable def lengths (M : Menu) : Lengths Node := fun e => incoming M e.1 e.2

def Represents (N : Model Taxon Node) (M : Menu) :=
  N.root = 0 ∧ N.taxon = leaf ∧ N.rank = Fin.val ∧ ∀ x y, N.edge x y ↔ x ∈ parents M y

def Good (M : Menu) :=
  ∀ v, (parents M v).Nodup ∧
    (∀ r ∈ M v, r.1.val < v.val ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧ incoming M r.1 v = r.2.1) ∧
    (if v = 0 then (parents M v).length = 0 ∧ (children M v).card = 2
     else ((M v).map fun r => r.2.2).sum = 10 ∧
       (if 7 ≤ v.val then (parents M v).length = 1 ∧ (children M v).card = 0
        else ((parents M v).length = 1 ∧ (children M v).card = 2) ∨
          ((parents M v).length = 2 ∧ (children M v).card = 1)))

/-- Scale by ten at each step to represent the parent probabilities exactly. -/
def extend (r : Row) (t : Table) : Table :=
  t.map fun p => (p.1+r.2.1, p.2*r.2.2)

def trace (M : Menu) : ℕ → Node → Node → Table
  | 0, x, y => if x = y then [(0,1)] else []
  | k+1, x, y =>
    if x = y then [(0,10^(k+1))]
    else if x.val < y.val then (M y).flatMap fun r => extend r (trace M k x r.1)
    else (M x).flatMap fun r => extend r (trace M k r.1 y)

def rows (M : Menu) (a b : Taxon) := trace M 20 (leaf a) (leaf b)

def mass (t : Table) (d : ℕ) :=
  ((t.filter fun r => r.1 == d).map Prod.snd).sum

def support (t : Table) : Set ℝ := {x | ∃ r ∈ t, x = (r.1 : ℝ)}

def masses (a b : Taxon) : Table :=
  if a = b then [(0,10)]
  else if a.val + b.val = 2 then [(4,10)]
  else if a.val + b.val = 4 then [(8,8),(12,2)]
  else if a = 1 ∨ b = 1 then [(6,5),(8,5)]
  else [(8,6),(10,4)]

def lawCheck (M : Menu) : Prop :=
  ∀ a b, (∀ r ∈ rows M a b, 0 < r.2 ∧ r.1 ∈ (masses a b).map Prod.fst) ∧
    (∀ r ∈ masses a b, 0 < r.2 ∧ r.1 ∈ (rows M a b).map Prod.fst ∧
      mass (rows M a b) r.1 = 10^19 * mass (masses a b) r.1)

end PairwiseBlob.Example
