import RadiusNonuniqueness.Finite.SplitConsistency
import RadiusNonuniqueness.Finite.SwapData

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RadiusNonuniqueness

theorem swap_topology_0 (b : Taxon) (t : TreeId) :
    relabelTopology (Equiv.swap (0 : Taxon) b) (topology t) =
      topology (swappedTree 0 b t) := by
  fin_cases b <;> fin_cases t <;> decide +kernel

theorem swap_covariance_0 (b : Taxon) (t : TreeId) (p : Coord) :
    mixture (swappedTree 0 b t) (Equiv.swap (0 : Taxon) b p.1,
      Equiv.swap (0 : Taxon) b p.2) = mixture t p := by
  simp only [← mixture_table_correct]
  revert p
  fin_cases b <;> fin_cases t <;> decide +kernel

end RadiusNonuniqueness
