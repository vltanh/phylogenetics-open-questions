module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace FrontierHistories

inductive GeneTree where
  | leaf (label : ℕ)
  | node (left right : GeneTree)
  deriving DecidableEq

namespace GeneTree

def pure (side : Finset ℕ) : GeneTree → Bool
  | .leaf x => decide (x ∈ side)
  | .node l r => pure side l && pure side r

def totalChoices : GeneTree → Type
  | .leaf _ => Unit
  | .node l r => Unit ⊕ (totalChoices l × totalChoices r)

noncomputable instance totalFintype : (t : GeneTree) → Fintype t.totalChoices
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r => by
    letI := totalFintype l
    letI := totalFintype r
    exact inferInstanceAs (Fintype (Unit ⊕ (l.totalChoices × r.totalChoices)))

/-- A pure clade may be retained as one lineage or split within its children.
A mixed clade may only be split. The leaf option represents its intersection with the side. -/
def sideChoices (side : Finset ℕ) : GeneTree → Type
  | .leaf _ => Unit
  | .node l r =>
    if pure side (.node l r) then totalChoices (.node l r)
    else sideChoices side l × sideChoices side r

def maximalPure (side : Finset ℕ) : GeneTree → List GeneTree
  | .leaf x => if x ∈ side then [.leaf x] else []
  | .node l r =>
    if pure side (.node l r) then [.node l r]
    else maximalPure side l ++ maximalPure side r

def frontCount : GeneTree → ℕ
  | .leaf _ => 1
  | .node l r => 1 + l.frontCount * r.frontCount

def caterpillar : ℕ → GeneTree
  | 0 => .leaf 0
  | n + 1 => .node (.leaf (n + 1)) (caterpillar n)

end GeneTree
end FrontierHistories
