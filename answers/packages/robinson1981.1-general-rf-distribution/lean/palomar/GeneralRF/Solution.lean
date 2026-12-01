module

public import GeneralRF.Main

@[expose] public section

namespace GeneralRFChallenge

open scoped BigOperators symmDiff
open Finset Polynomial GeneralRF

variable {α : Type*} [DecidableEq α]

theorem trivial_card (U : Finset α) (hU : 2 ≤ U.card) :
    (trivialSplits U).card = U.card + 1 := by
  exact GeneralRF.trivial_card U hU

theorem trivial_extension_injective (D : Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, Disjoint A D) :
    Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2)
      (↑(F ×ˢ D.powerset) : Set (Finset α × Finset α)) := by
  exact GeneralRF.trivial_extension_injective D F hF

theorem allFamilies_product (U : Finset α) (hU : U.Nonempty) :
    allFamilies U = extendFamily (trivialSplits U) (coreFamilies U) := by
  exact GeneralRF.allFamilies_product U hU

theorem splitDistance_product {D A B K L : Finset α}
    (hA : Disjoint A D) (hB : Disjoint B D) (hK : K ⊆ D) (hL : L ⊆ D) :
    splitDistance (A ∪ K) (B ∪ L) = splitDistance A B + splitDistance K L := by
  exact GeneralRF.splitDistance_product hA hB hK hL

theorem general_rf_factor (U : Finset α) (hU : 2 ≤ U.card)
    (F : Finset (Finset α)) (hF : F ∈ allFamilies U) :
    distancePolynomial (allFamilies U) F =
      distancePolynomial (coreFamilies U) (F \ trivialSplits U) *
        (1 + X) ^ (U.card + 1) := by
  exact GeneralRF.general_rf_factor U hU F hF

theorem dynamic_eq_cutPolynomial (q : ℕ → Poly) (T : Core) :
    dynamicPolynomial q T = cutPolynomial q T := by
  exact GeneralRF.dynamic_eq_cutPolynomial q T

theorem dynamic_support_card_le (q : ℕ → Poly) (T : Core) :
    (dynamicTable q T).support.card ≤ T.mass + 1 := by
  exact GeneralRF.dynamic_support_card_le q T

theorem choices_card (T : Core) : Fintype.card (Choices T) = 2 ^ T.edges := by
  exact GeneralRF.choices_card T

theorem star_degree (w : ℕ) : (starPolynomial w).natDegree ≤ w - 1 := by
  exact GeneralRF.star_degree w

theorem cutTerm_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) (c : Choices T) :
    (cutTerm q T c).natDegree ≤ T.mass + T.edges - openWeight T c := by
  exact GeneralRF.cutTerm_degree q hq T hT c

theorem dynamic_coefficient_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) (w : ℕ) :
    ((dynamicTable q T).coeff w).natDegree ≤ T.mass + T.edges := by
  exact GeneralRF.dynamic_coefficient_degree q hq T hT w

theorem dynamic_polynomial_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) :
    (dynamicPolynomial q T).natDegree ≤ T.mass + T.edges - 1 := by
  exact GeneralRF.dynamic_polynomial_degree q hq T hT

theorem full_dynamic_eq_cut (n : ℕ) (T : Core) :
    fullDynamicPolynomial n T = (1 + X) ^ n * cutPolynomial starPolynomial T := by
  exact GeneralRF.full_dynamic_eq_cut n T

end GeneralRFChallenge
