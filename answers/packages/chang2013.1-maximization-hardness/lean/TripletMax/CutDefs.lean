module

public import TripletMax.CostDefs
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace TripletMax

abbrev Edges := List (ℕ × ℕ)

def GraphOn (V : Clade) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2

def crosses (e : ℕ × ℕ) (A : Clade) : ℕ :=
  if e.1 ∈ A then if e.2 ∈ A then 0 else 1
  else if e.2 ∈ A then 1 else 0

def cut (E : Edges) (A : Clade) := (E.map (fun e => crosses e A)).sum

def cherryGene (e : ℕ × ℕ) : Tree := .fork (.leaf e.1) (.leaf e.2)

def pairs (E : Edges) : Family := E.map cherryGene

def withTaxa (X : Clade) (E : Edges) : Family :=
  pairs E ++ (X.sort (· ≤ ·)).map Tree.leaf

def CutAtLeast (V : Clade) (E : Edges) (k : ℕ) : Prop :=
  ∃ A ⊆ V, k ≤ cut E A

def width (V : Clade) (E : Edges) : ℕ := 2 * E.length + V.card * E.length + 1

def spacers (V : Clade) (E : Edges) : Clade :=
  (Finset.range (width V E)).image fun i => V.sup id + 1 + i

def host (V : Clade) (E : Edges) : Clade := V ∪ spacers V E

def MainCost (c : Goal) : Prop := c = .DC ∨ c = .L ∨ c = .DL

end TripletMax
