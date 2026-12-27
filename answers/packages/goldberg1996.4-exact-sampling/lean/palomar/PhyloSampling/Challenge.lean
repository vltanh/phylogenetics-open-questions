module

public import PhyloSampling.Definitions

public section

open scoped BigOperators
open PhyloSampling

namespace PhyloSamplingChallenge

theorem components_from_entries {n k r : ℕ} (profile : Profile n k r)
    (root : Fin n) (parent : ParentMap n) (hp : rootConnected root parent)
    (j : Fin k) (s : Fin r) (chosen : Finset (Fin n))
    (hchosen : componentRepresentatives profile parent j s chosen) :
    chosen.card = (if profile root j = s then 1 else 0) + incomingCount profile parent j s := by
  sorry

theorem parent_partition {n : ℕ} (allowed : Admission n) (root v : Fin n) (h : v ≠ root)
    (valid : ParentMap n → Prop) [DecidablePred valid] :
    ((histories root allowed).filter valid).card =
      ∑ u, ((histories root (fixParent allowed v u)).filter valid).card := by
  sorry

theorem completion_path_probability (count : ℕ → ℚ) (steps : ℕ)
    (positive : ∀ i ≤ steps, 0 < count i) :
    (∏ i ∈ Finset.range steps, count (i+1) / count i) = count steps / count 0 := by
  sorry

end PhyloSamplingChallenge
