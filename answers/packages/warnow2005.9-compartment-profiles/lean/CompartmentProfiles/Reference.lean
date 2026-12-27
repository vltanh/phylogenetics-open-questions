module
public import CompartmentProfiles.ReferenceDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

/-- `overlap` Every overlapping subproblem prefers a quartet different from the full optimum. -/
theorem overlapping_quartets :
    (∀ t, referenceScores univ t = (![6,8,8] : Fin 3 → ℕ) t) ∧
    (∀ i t, referenceScores {i} t = (![4,3,4] : Fin 3 → ℕ) t) := by
  constructor
  · intro t
    fin_cases t <;> decide
  · intro i t
    fin_cases i <;> fin_cases t <;> decide

end CompartmentProfilesProof
