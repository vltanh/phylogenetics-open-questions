import TkfReversal.AlignmentDefs
import TkfReversal.TKF

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem reverseGapData_involutive {α : Type*} (g : GapData α) :
    reverseGapData (reverseGapData g) = g := by
  cases g
  simp [reverseGapData, reverseGap_involutive]

theorem reverseGapData_valid {α : Type*} (g : GapData α) (hg : ValidGap g) :
    ValidGap (reverseGapData g) := by
  simpa [ValidGap, reverseGapData, gapCount_reverseGap] using And.symm hg

theorem reverseAlignment_involutive {α : Type*} (A : Alignment α) :
    reverseAlignment (reverseAlignment A) = A := by
  induction A with
  | final g => simp [reverseAlignment, reverseGapData_involutive]
  | matched g x y A ih => simp [reverseAlignment, reverseGapData_involutive, ih]

theorem reverseAlignment_valid {α : Type*} (A : Alignment α) (hA : ValidAlignment A) :
    ValidAlignment (reverseAlignment A) := by
  revert hA
  induction A with
  | final g =>
      intro hA
      exact reverseGapData_valid g hA
  | matched g x y A ih =>
      intro hA
      exact ⟨reverseGapData_valid g hA.1, ih hA.2⟩

theorem alignmentProfile_reverse {α : Type*} (A : Alignment α) :
    alignmentProfile (reverseAlignment A) = reverseProfile (alignmentProfile A) := by
  induction A with
  | final g => rfl
  | matched g x y A ih => simp [alignmentProfile, reverseAlignment, reverseProfile,
      reverseGapData, ih]

theorem alignment_rows_reverse {α : Type*} (A : Alignment α) :
    upperWord (reverseAlignment A) = lowerWord A ∧
      lowerWord (reverseAlignment A) = upperWord A := by
  induction A with
  | final g => exact ⟨rfl, rfl⟩
  | matched g x y A ih =>
      simp [upperWord, lowerWord, reverseAlignment, reverseGapData, ih.1, ih.2]

theorem alignment_homology_reverse {α : Type*} (A : Alignment α) :
    homology (alignmentProfile (reverseAlignment A)) =
      (homology (alignmentProfile A)).map Prod.swap := by
  rw [alignmentProfile_reverse, homology_reverse]

theorem gapEmission_reverse {α : Type*} (π : α → ℝ) (g : GapData α) :
    gapEmission π (reverseGapData g) = gapEmission π g := by
  exact mul_comm _ _

theorem emissionWeight_reverse {α : Type*} (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    emissionWeight π P (reverseAlignment A) = emissionWeight π P A := by
  induction A with
  | final g => exact gapEmission_reverse π g
  | matched g x y A ih =>
      simp only [reverseAlignment, emissionWeight, gapEmission_reverse, ih, hrev y x]

theorem tkf2_joint_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    jointWeight p π P (reverseAlignment A) = jointWeight p π P A := by
  rw [jointWeight, jointWeight, alignmentProfile_reverse, tkf2_profile_reversal,
    emissionWeight_reverse π P hrev]

theorem tkf2_reversal_complete {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (A : Alignment α) (hA : ValidAlignment A) :
    ValidAlignment (reverseAlignment A) ∧
      reverseAlignment (reverseAlignment A) = A ∧
      upperWord (reverseAlignment A) = lowerWord A ∧
      lowerWord (reverseAlignment A) = upperWord A ∧
      homology (alignmentProfile (reverseAlignment A)) =
        (homology (alignmentProfile A)).map Prod.swap ∧
      jointWeight p π P (reverseAlignment A) = jointWeight p π P A := by
  exact ⟨reverseAlignment_valid A hA, reverseAlignment_involutive A,
    (alignment_rows_reverse A).1, (alignment_rows_reverse A).2,
    alignment_homology_reverse A, tkf2_joint_reversal p π P hrev A⟩

theorem conditional_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (prior : List α → ℝ) (A : Alignment α) (hx : prior (upperWord A) ≠ 0) :
    conditionalWeight p π P prior (reverseAlignment A) =
      (prior (upperWord A) / prior (lowerWord A)) * conditionalWeight p π P prior A := by
  simp only [conditionalWeight, tkf2_joint_reversal p π P hrev,
    (alignment_rows_reverse A).1]
  by_cases hy : prior (lowerWord A) = 0
  · simp [hy]
  · field_simp [hx, hy]
    <;> ring

end TkfReversal
