module

public import TripletMax.CutDefs
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace TripletMax

open Finset

/-- Complete a partial tree by extending its root towards the missing labels. -/
def fill (X : Clade) (g : Tree) : Tree := spine g ((X \ leaves g).sort (· ≤ ·))

def wedge (e : ℕ × ℕ) (z : ℕ) := Tree.fork (cherryGene e) (.leaf z)

def branchGene (X : Clade) (e : ℕ × ℕ) (z : ℕ) : Tree := fill X (wedge e z)

def pairGene (X : Clade) (u v : ℕ) : Tree := fill X (cherryGene (u,v))

def depthSum (t : Tree) : ℕ := ∑ x ∈ leaves t, depth t {x}

def peak (n : ℕ) : ℕ := (n * (n + 1) - 2) / 2

def topPair (t : Tree) (e : ℕ × ℕ) : ℕ :=
  if lca t {e.1,e.2} = [] then 1 else 0

def Tagged (X : Clade) (e : ℕ × ℕ) (z : ℕ) : Prop :=
  e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2 ∧ z ∈ X ∧ e.1 ≠ z ∧ e.2 ≠ z

def anchor (V : Clade) (e : ℕ × ℕ) := V.sup id + 1 + Nat.pair e.1 e.2

def universeOf (V : Clade) (E : Edges) := V ∪ (E.map (anchor V)).toFinset

def dupInput (V : Clade) (E : Edges) :=
  E.map fun e => branchGene (universeOf V E) e (anchor V e)

def orderOn (X : Clade) (L : List ℕ) : Prop := L.Nodup ∧ L.toFinset = X

def earlier (L : List ℕ) (u v : ℕ) : ℕ := min (L.idxOf u) (L.idxOf v)

def OrderModel (t : Tree) (L : List ℕ) : Prop :=
  orderOn (leaves t) L ∧
  ∀ u ∈ leaves t, ∀ v ∈ leaves t, u ≠ v → depth t {u,v} = earlier L u v

def sumPosition (E : Edges) (L : List ℕ) : ℕ :=
  (E.map (fun e => 1 + earlier L e.1 e.2)).sum

def EarlyCover (V : Clade) (E : Edges) (k : ℕ) : Prop :=
  ∃ L, orderOn V L ∧ sumPosition E L ≤ k

def bonus (n b : ℕ) : ℕ := peak n + b * (n-2)

def ordinary (n b : ℕ) : ℕ := peak n + b * (n-3)

def repeatCount (m n b : ℕ) : ℕ := m * (n + b) + 1

def guarded (X : Clade) (E : Edges) (z x y b : ℕ) : Family :=
  let r := repeatCount E.length X.card b
  (E.map fun e => branchGene X e z) ++ List.replicate r (pairGene X z x) ++
    List.replicate r (pairGene X z y)

def benchmark (m n b : ℕ) : ℕ :=
  m * ordinary n b + repeatCount m n b * (bonus n b + bonus n b)

def topSide : Tree → Clade
  | .leaf x => {x}
  | .fork l _ => leaves l

def extended (V A : Clade) (E : Edges) : Clade :=
  A ∪ ((E.filter (fun e => decide (e.1 ∉ A))).map (anchor V)).toFinset

end TripletMax
