module

public import PLRDiameter.MetricDefs

@[expose] public section

namespace PLRDiameter.Cutoff

def species : SpeciesShape := .fork .tip .tip

def multiplicity (p : Path) : Nat := if p = [false] then 2 else 1

def first : GeneTree SpeciesShape.Gene :=
  .node [] .duplication
    [.node [] .duplication [.leaf ([false], 0), .leaf ([true], 0)],
      .leaf ([false], 1)]

def second : GeneTree SpeciesShape.Gene :=
  .node [] .speciation
    [.node [false] .duplication [.leaf ([false], 0), .leaf ([false], 1)],
      .leaf ([true], 0)]

def toSecond : GeneTree SpeciesShape.Gene → GeneTree SpeciesShape.Gene
  | .leaf g => .leaf g
  | .node _ _ _ => second

def toFirst : GeneTree SpeciesShape.Gene → GeneTree SpeciesShape.Gene
  | .leaf g => .leaf g
  | .node _ _ _ => first

end PLRDiameter.Cutoff
