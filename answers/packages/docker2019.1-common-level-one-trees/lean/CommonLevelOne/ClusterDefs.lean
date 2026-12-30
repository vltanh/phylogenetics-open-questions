module

public import CommonLevelOne.Defs

@[expose] public section

namespace CommonLevelOne

variable {α β V I : Type}

namespace Tree

/-- Rooted binary isomorphism fixing each taxon and forgetting the order of siblings. -/
inductive Iso : Tree α → Tree α → Prop where
  | leaf (x) : Iso (.leaf x) (.leaf x)
  | direct {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | swapped {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

variable [DecidableEq α]

def taxa (t : Tree α) : Finset α := t.leaves.toFinset

def Clade (C : Finset α) : Tree α → Prop
  | .leaf x => C = {x}
  | .fork u v => C = u.taxa ∪ v.taxa ∨ Clade C u ∨ Clade C v

def frameSet [DecidableEq β] (f : β → Finset α) (t : Tree β) : Finset α :=
  t.leaves.toFinset.biUnion f

def frameFork [DecidableEq β] (f : β → Finset α) (C : Finset α) : Tree β → Prop
  | .leaf _ => False
  | .fork u v => C = frameSet f (.fork u v) ∨ frameFork f C u ∨ frameFork f C v

end Tree

namespace Network

variable [DecidableEq α]

def appears (N : Network α V) (C : Finset α) (σ : V → Bool) : Prop :=
  Tree.Clade C (N.realize σ)

def candidate (N : Network α V) (C : Finset α) : Prop :=
  N.appears C (fun _ => false) ∨ N.appears C (fun _ => true)

/-- A leaf has no switch. A fork is marked by the switch of its local frame. -/
def Mark (C : Finset α) (σ : V → Bool) (u : Option V) : Network α V → Prop :=
  Network.rec (fun x => u = none ∧ C = {x})
    (fun _ v f0 f1 child marked =>
      (u = some v ∧ Tree.frameFork (fun i => labels (child i)) C
        (if σ v then f1 else f0)) ∨ ∃ i, marked i)

def Encodes (N : Network α V) (L : Finset α → Atom V) : Prop :=
  ∀ C σ, N.appears C σ ↔ (L C).eval σ = true

end Network

def CommonTree (N₀ : Network α V) (N : I → Network α V) (σ : V → Bool) : Prop :=
  ∀ i, Tree.Iso (N₀.realize σ) ((N i).realize σ)

abbrev CandidatePairs [DecidableEq α] (N₀ : Network α V) (N : I → Network α V) :=
  {p : I × Finset α // N₀.candidate p.2 ∨ (N p.1).candidate p.2}

def clusterEdges [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (p : CandidatePairs N₀ N) : Equation V :=
  Equation.compare (L₀ p.val.2) (L p.val.1 p.val.2)

def Observed (L : Q → Atom V) (v : V) : Prop :=
  ∃ C, (L C).vertex = some v

end CommonLevelOne
