module

public import WeightedOrchardMu.Defs

public section

namespace WeightedOrchardMu.OpenGoals

def same_reduction_same_encoding {g h g' : Graph} (p : ℕ × ℕ)
    (_hg : valid g) (_hh : valid h) (_taxa : g.taxa = h.taxa)
    (_same : encoding g = encoding h) (_move : legalReduction g p g') : Prop :=
    ∃ h', legalReduction h p h' ∧ encoding g' = encoding h'

def strong_orchard_encoding {g h : Graph}
    (_hg : valid g) (_hh : valid h) (_taxa : g.taxa = h.taxa)
    (_orchard : Orchard g) (_same : encoding g = encoding h) : Prop := LabelIso g h

end WeightedOrchardMu.OpenGoals
