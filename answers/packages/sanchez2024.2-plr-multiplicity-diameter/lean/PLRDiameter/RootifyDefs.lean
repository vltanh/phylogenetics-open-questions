module

public import PLRDiameter.Defs

@[expose] public section

namespace PLRDiameter.GeneTree

variable {G : Type}

/-- Keep the full gene-tree topology and extant labels; put every internal
vertex at the species root and label it duplication. -/
def rootify : GeneTree G → GeneTree G
  | .leaf g => .leaf g
  | .node _ _ ts => .node [] .duplication (ts.map rootify)

def mapDepthSum (σ : G → Path) (t : GeneTree G) : Nat :=
  (t.internals.map fun u => (u.species σ).length).sum

def specCount (t : GeneTree G) : Nat :=
  (t.internals.filter fun u => u.label == .speciation).length

end PLRDiameter.GeneTree
