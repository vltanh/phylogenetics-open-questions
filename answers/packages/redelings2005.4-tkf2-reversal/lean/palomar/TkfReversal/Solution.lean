import TkfReversal.Main

open scoped BigOperators Classical

namespace TkfReversalChallenge

open TkfReversal

theorem scalarGap_criterion (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ)
    (hne : a true * z true ≠ 0) :
    (∀ g, scalarGapWeight d a z T (reverseGap g) = scalarGapWeight d a z T g) ↔
      T true true = T false false ∧ a true * z true = a false * z false := by
  exact TkfReversal.scalarGap_criterion d a z T hne

theorem kernel_gap_criterion (K : Kernel)
    (hne : leftEntry K false .insert * rightExit K false .insert ≠ 0) :
    (∀ left right g, gapWeight K left right (reverseGap g) = gapWeight K left right g) ↔
      Balanced K := by
  exact TkfReversal.kernel_gap_criterion K hne

theorem profile_weight_factorization (K : Kernel) (left : Bool) (A : Profile) :
    wordWeightFrom K left (profileWord A) = blockWeightFrom K left A := by
  exact TkfReversal.profile_weight_factorization K left A

theorem profileWeight_reversal (K : Kernel) (hK : Balanced K) (A : Profile) :
    profileWeight K (reverseProfile A) = profileWeight K A := by
  exact TkfReversal.profileWeight_reversal K hK A

theorem geometricLift_balanced (K : Kernel) (hK : Balanced K) (r : ℝ) :
    Balanced (geometricLift r K) := by
  exact TkfReversal.geometricLift_balanced K hK r

theorem finite_boundary_marginal {n : ℕ} (K : Kernel) (r : ℝ)
    (edges : Fin n → State × State) :
    (∑ cut : Fin n → Bool, ∏ i, boundaryWeight K r (edges i) (cut i)) =
      ∏ i, (geometricLift r K).step (edges i).1 (edges i).2 := by
  exact TkfReversal.finite_boundary_marginal K r edges

theorem fragmentMarginal_eq_wordWeight (K : Kernel) (r : ℝ) (w : List State) :
    fragmentMarginal K r w = wordWeight (geometricLift r K) w := by
  exact TkfReversal.fragmentMarginal_eq_wordWeight K r w

theorem tkf2_hidden_fragment_formula (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) =
      profileWeight (tkf2Kernel p) A := by
  exact TkfReversal.tkf2_hidden_fragment_formula p A

theorem tkf_balance_identity (p : Rates) :
    beta p = rho p * (1 - alpha p) * kappa p := by
  exact TkfReversal.tkf_balance_identity p

theorem fragmentKernel_balanced (p : Rates) : Balanced (fragmentKernel p) := by
  exact TkfReversal.fragmentKernel_balanced p

theorem tkf2Kernel_balanced (p : Rates) : Balanced (tkf2Kernel p) := by
  exact TkfReversal.tkf2Kernel_balanced p

theorem tkf2_profile_reversal (p : Rates) (A : Profile) :
    profileWeight (tkf2Kernel p) (reverseProfile A) = profileWeight (tkf2Kernel p) A := by
  exact TkfReversal.tkf2_profile_reversal p A

theorem tkf2_marginal_reversal (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord (reverseProfile A)) =
      fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) := by
  exact TkfReversal.tkf2_marginal_reversal p A

theorem reverseGap_involutive (g : List Bool) : reverseGap (reverseGap g) = g := by
  exact TkfReversal.reverseGap_involutive g

theorem reverseProfile_involutive (A : Profile) :
    reverseProfile (reverseProfile A) = A := by
  exact TkfReversal.reverseProfile_involutive A

theorem rowLength_reverse (side : Bool) (A : Profile) :
    rowLength side (reverseProfile A) = rowLength (!side) A := by
  exact TkfReversal.rowLength_reverse side A

theorem homology_reverse (A : Profile) :
    homology (reverseProfile A) = (homology A).map Prod.swap := by
  exact TkfReversal.homology_reverse A

theorem reverseAlignment_involutive {α : Type*} (A : Alignment α) :
    reverseAlignment (reverseAlignment A) = A := by
  exact TkfReversal.reverseAlignment_involutive A

theorem reverseAlignment_valid {α : Type*} (A : Alignment α) (hA : ValidAlignment A) :
    ValidAlignment (reverseAlignment A) := by
  exact TkfReversal.reverseAlignment_valid A hA

theorem alignment_rows_reverse {α : Type*} (A : Alignment α) :
    upperWord (reverseAlignment A) = lowerWord A ∧
      lowerWord (reverseAlignment A) = upperWord A := by
  exact TkfReversal.alignment_rows_reverse A

theorem alignment_homology_reverse {α : Type*} (A : Alignment α) :
    homology (alignmentProfile (reverseAlignment A)) =
      (homology (alignmentProfile A)).map Prod.swap := by
  exact TkfReversal.alignment_homology_reverse A

theorem emissionWeight_reverse {α : Type*} (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    emissionWeight π P (reverseAlignment A) = emissionWeight π P A := by
  exact TkfReversal.emissionWeight_reverse π P hrev A

theorem tkf2_joint_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    jointWeight p π P (reverseAlignment A) = jointWeight p π P A := by
  exact TkfReversal.tkf2_joint_reversal p π P hrev A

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
  exact TkfReversal.tkf2_reversal_complete p π P hrev A hA

theorem conditional_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (prior : List α → ℝ) (A : Alignment α) (hx : prior (upperWord A) ≠ 0) :
    conditionalWeight p π P prior (reverseAlignment A) =
      (prior (upperWord A) / prior (lowerWord A)) * conditionalWeight p π P prior A := by
  exact TkfReversal.conditional_reversal p π P hrev prior A hx

end TkfReversalChallenge
