import HomoplasyCompletion.Defs

namespace HomoplasyCompletion

open Finset
open scoped BigOperators

theorem reachable_append (family : Finset Mask) (rest : List (Finset Mask)) (target : Mask) :
    target ∈ reachable (family :: rest) ↔
      ∃ a ∈ family, ∃ b ∈ reachable rest, a ∪ b = target := by
  sorry

theorem four_witness_rows {n m copies : ℕ} (h : Phase n m copies)
    (i j : Fin m) (hconflict : PairConflict h i j) :
    ∃ witness : Finset (Fin n), witness.card ≤ 4 ∧
      witness.biUnion (fun r => GametesInRow h r i j) = univ := by
  sorry

theorem actual_is_potential {n m copies : ℕ} (data : Data n m)
    (h : Phase n m copies) (i j : Fin m)
    (hfits : FitsOn data h univ) (hconflict : PairConflict h i j) :
    Potential (copies := copies) data i j := by
  sorry

theorem glue_phases {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      ∀ block ∈ groups, EqualOn block h (localPhase block) := by
  sorry

theorem hamming_additive {m : ℕ} (groups : Finset (Sites m))
    (hpartition : IsPartition groups) (a b : Word m) :
    HammingOn univ a b = ∑ block ∈ groups, HammingOn block a b := by
  sorry

/-- Theorem 1 assumes the complete-data Buneman decomposition.
Both ordinary parsimony and the additive constant-site penalty fit this interface. -/
theorem optimal_completion_from_blocks {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (globalCost : Phase n m copies → ℕ)
    (blockCost : Sites m → Phase n m copies → ℕ)
    (hdecompose : ∀ h : Phase n m copies, FitsOn data h univ →
      globalCost h = ∑ block ∈ groups, blockCost block h)
    (hlocality : ∀ block ∈ groups, ∀ h k, EqualOn block h k →
      blockCost block h = blockCost block k)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block)
    (hoptimal : ∀ block ∈ groups, ∀ h, FitsOn data h block →
      blockCost block (localPhase block) ≤ blockCost block h) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      globalCost h = (∑ block ∈ groups, blockCost block (localPhase block)) ∧
      ∀ k : Phase n m copies, FitsOn data k univ → globalCost h ≤ globalCost k := by
  sorry

theorem projected_terminals {n m copies : ℕ} {data : Data n m}
    {vertices : Finset (Word m)} (hexplains : Explains (copies := copies) data vertices)
    (cols : Sites m) :
    ∃ h : Phase n m copies, FitsOn data h cols ∧
      ∀ r c, h r c ∈ vertices := by
  sorry

end HomoplasyCompletion
