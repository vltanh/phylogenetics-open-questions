module
public import ThirteenLower
public import ObstructionLower
public import ObstructionWitnesses
public import AllNLimits
public import PartialDeckGap
public import TightSpineSize

@[expose] public section
namespace UniversalHeight
open LeafGrowth

/-- Catalogued question at the first two orders beyond the published table. -/
theorem orders_twelve_thirteen :
    ((∀ H:Tree,Universal 12 H → 28≤leaves H) ∧
     (∀ H:Tree,Universal 12 H → leaves H=28 → height H=11) ∧
     ∃ H:Tree,Universal 12 H ∧ leaves H=28 ∧ height H=11) ∧
    ((∀ H:Tree,Universal 13 H → 30≤leaves H) ∧
     ∃ H:Tree,Universal 13 H ∧ leaves H=30 ∧ height H=12) :=
  ⟨⟨universal_twelve_lower,universal_twelve_min_height,twelveHost,
     twelve_witness.2.2,twelve_witness.1,twelve_witness.2.1⟩,order_thirteen⟩

#print axioms orders_twelve_thirteen
#print axioms Obstruction.deletion_witnesses
#print axioms fifteen_obstruction_lower
#print axioms AllN.height_optimal_construction
#print axioms AllN.exact_count
#print axioms AllN.ratio_liminf
#print axioms AllN.ratio_limsup
#print axioms PartialDeck.sharp_gap

end UniversalHeight
