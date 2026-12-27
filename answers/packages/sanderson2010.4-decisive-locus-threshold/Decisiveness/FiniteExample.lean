import Mathlib.Data.Rat.Defs

namespace Decisiveness

/-- Exact rational arithmetic for the 1000-taxon, 165-locus finite bound.
The coefficients count the taxon triples and the four-locus subsets. -/
theorem thousand_taxon_bound :
    ((1000*999*998 : ℚ)/6) * ((7:ℚ)/8)^165 +
      ((165*164*163*162 : ℚ)/24) * ((15:ℚ)/16)^1000 < (4487:ℚ)/100000 := by
  decide +kernel

end Decisiveness
