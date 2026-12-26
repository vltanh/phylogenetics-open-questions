import UstarQuintet.Defs

namespace UstarQuintet

/-- The six displayed inputs are actual binary trees on distinct labels 0,...,4. -/
theorem witness_labels :
    (∀ t : Fin 3, (firstLaw t).labels.Perm [0,1,2,3,4]) ∧
    (∀ t : Fin 3, (secondLaw t).labels.Perm [0,1,2,3,4]) := by
  decide

/-- Uniform weights 1/3 on the two triples give equal distances on all six taxa. -/
theorem six_taxon_equal_distances :
    ∀ a b : Fin 6, distanceSum firstLaw a b = distanceSum secondLaw a b := by
  decide

/-- The split 13 | 0245 has different probabilities, 1/3 and 0. -/
theorem six_taxon_different_splits :
    cherry13Count firstLaw = 1 ∧ cherry13Count secondLaw = 0 := by
  decide

end UstarQuintet
