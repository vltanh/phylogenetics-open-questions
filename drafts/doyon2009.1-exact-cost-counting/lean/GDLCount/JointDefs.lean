module

public import GDLCount.CostDefs

@[expose] public section

namespace GDLCount.SpeciesTree

noncomputable def duplicationCount (s : SpeciesTree) (t : Tree)
    (a : Tree.Assignment s.State t) : ℕ :=
  Tree.cost (vertexCost 1) (s.edgeCost 0) t a

noncomputable def lossCount (s : SpeciesTree) (t : Tree)
    (a : Tree.Assignment s.State t) : ℕ :=
  Tree.cost (vertexCost 0) (s.edgeCost 1) t a

def jointRadix (s : SpeciesTree) (t : Tree) : ℕ :=
  t.internal * (2 * s.vertices.card) + 1

noncomputable def numberAtEvents (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Tree.Assignment s.State t =>
    Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    Tree.root t a = c ∧ s.duplicationCount t a = d ∧ s.lossCount t a = l).card

end GDLCount.SpeciesTree
