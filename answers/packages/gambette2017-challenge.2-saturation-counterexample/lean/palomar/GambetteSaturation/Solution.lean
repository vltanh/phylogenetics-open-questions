import GambetteSaturation.Finite

/-! Solution wrappers match the Challenge declarations; proof library has no admissions. -/
namespace GambetteSaturationSubmission
open GambetteCertificates

theorem four_leaf_unique :
    ∀ a b c h : Fin 4,
      a ≠ b → a ≠ c → a ≠ h → b ≠ c → b ≠ h → c ≠ h →
      core4 ⊆ gall7 a b c h →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ h = 3 := by
  exact GambetteCertificates.four_leaf_unique

theorem attachment_unique :
    ∀ i : Fin 10,
      Nat.testBit (attachmentMask i) 0 = true ↔ i.val = 2 := by
  exact GambetteCertificates.attachment_unique

theorem defining_subset_target :
    Nat.land targetMask definingMask = definingMask := by
  exact GambetteCertificates.defining_subset_target

theorem every_competitor_misses :
    ∀ i : Fin 5, Nat.land (competitorMask i) targetMask ≠ targetMask := by
  exact GambetteCertificates.every_competitor_misses

theorem omissions_disjoint :
    ∀ i j : Fin 5, i ≠ j → Nat.land (omittedMask i) (omittedMask j) = 0 := by
  exact GambetteCertificates.omissions_disjoint

end GambetteSaturationSubmission
