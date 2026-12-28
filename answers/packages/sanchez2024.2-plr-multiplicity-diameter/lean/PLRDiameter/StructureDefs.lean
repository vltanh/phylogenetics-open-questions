module

public import PLRDiameter.RootifyDefs

@[expose] public section

namespace PLRDiameter.GeneTree

variable {G : Type}

/-- Every internal gene vertex has exactly two children. -/
def Binary : GeneTree G → Prop
  | .leaf _ => True
  | .node _ _ ts => ts.length = 2 ∧ ∀ u ∈ ts, Binary u

/-- Erasing maps and event labels preserves the full ordered, leaf-labelled shape. -/
def SameTopology (t u : GeneTree G) : Prop := rootify t = rootify u

end PLRDiameter.GeneTree
