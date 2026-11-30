import GambetteSaturation.Defs

/-!
Five all-order finite certificates supporting the paper.
These are numerical/finite combinatorial statements, not a formal
classification of all level-1 phylogenetic networks.
Source-reviewed draft; Lean compilation and kernel checking not performed.
-/
namespace GambetteCertificates

/-- The four prescribed core triplets select exactly one labeled
    simple four-leaf gall among all 24 possible labeled orders. -/
theorem four_leaf_unique :
    ∀ a b c h : Fin 4,
      a ≠ b → a ≠ c → a ≠ h → b ≠ c → b ≠ h → c ≠ h →
      core4 ⊆ gall7 a b c h →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ h = 3 := by
  decide

/-- The fifth triplet 01|2 (bit zero) selects only attachment #2,
    which subdivides core arc (u,0), out of 10 insertion positions. -/
theorem attachment_unique :
    ∀ i : Fin 10,
      Nat.testBit (attachmentMask i) 0 = true ↔ i.val = 2 := by
  decide

/-- The five selected target triplets belong to the full displayed set. -/
theorem defining_subset_target :
    Nat.land targetMask definingMask = definingMask := by
  decide

/-- Five genuine competitors do not display all the target triplets. -/
theorem every_competitor_misses :
    ∀ i : Fin 5, Nat.land (competitorMask i) targetMask ≠ targetMask := by
  decide

/-- Their omitted target triplets are pairwise disjoint; this is
    the finite certificate for the exact lower bound five. -/
theorem omissions_disjoint :
    ∀ i j : Fin 5, i ≠ j → Nat.land (omittedMask i) (omittedMask j) = 0 := by
  decide

end GambetteCertificates
