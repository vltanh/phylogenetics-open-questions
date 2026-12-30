module

public import GDLCount.Defs
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace GDLCount.Tree

variable {C : Type*}

/-- Total additive vertex and edge cost of a vertex mapping. -/
def cost (v : Tree → C → ℕ) (e : C → C → ℕ) :
    (t : Tree) → Assignment C t → ℕ
  | .leaf x, a => v (.leaf x) a
  | .fork l r, a => v (.fork l r) a.1 +
      (e a.1 (root l a.2.1) + cost v e l a.2.1) +
      (e a.1 (root r a.2.2) + cost v e r a.2.2)


end GDLCount.Tree

namespace GDLCount.SpeciesTree

noncomputable def histogram (s : SpeciesTree) (D L : ℕ) (t : Tree) (c : s.State) : Polynomial ℕ :=
  Tree.dp s.allowed (fun c d => compatible c.val d.val)
    (fun t c => Polynomial.X ^ vertexCost D t c)
    (fun c d => Polynomial.X ^ s.edgeCost L c d) t c

noncomputable def numberAtCost (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Tree.Assignment s.State t =>
    Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    Tree.root t a = c ∧ Tree.cost (vertexCost D) (s.edgeCost L) t a = k).card

end GDLCount.SpeciesTree
