module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

abbrev Arcs := Finset (ℕ × ℕ)

/-- Rooted trinets in the single-card obstruction, with labels a=1, b=8, c=9. -/
def withTwoReticulations : Arcs :=
  {(0, 1), (0, 2), (2, 4), (2, 5), (4, 5), (4, 6), (5, 6), (6, 10), (10, 8), (10, 9)}

def afterCollapse : Arcs := {(0, 1), (0, 10), (10, 8), (10, 9)}

def retainedBlob : Finset ℕ := {2, 4, 5, 6}

def reticulations (arcs : Arcs) : Finset ℕ :=
  (arcs.image Prod.snd).filter fun v => (arcs.filter fun arc => arc.2 = v).card = 2

/-- Contract a two-attachment blob and suppress its resulting unary vertex.
    The boundary endpoints outside the blob are given separately. -/
def collapseTwoAttachment (blob : Finset ℕ) (entry exit : ℕ) (arcs : Arcs) : Arcs :=
  insert (entry, exit) (arcs.filter fun arc => arc.1 ∉ blob ∧ arc.2 ∉ blob)

def queryArity (taxa level : ℕ) : ℕ := min taxa (max 3 (level + 1))

end OutgroupRestriction
