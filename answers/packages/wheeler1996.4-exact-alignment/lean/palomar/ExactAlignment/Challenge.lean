import ExactAlignment.Core

open ExactAlignment
open scoped BigOperators

namespace ExactAlignmentChallenge

theorem exact_le_static {n : ℕ} {α : Type} [Fintype α] (t : ParentTree n)
    (c : Option α → Option α → ℝ) (observed : Fin n → List α) (a : ExactAlignment.Matrix n α)
    (hc : ∀ x y, 0 ≤ c x y) (hsym : ∀ x y, c x y = c y x)
    (hgap : c none none = 0) (ha : leafMatrix t observed a) :
    exactCost t c observed ≤ staticCost t c a := by
  sorry

theorem three_tip_static_witness :
    ∃ a : ExactAlignment.Matrix 3 DNA, validMSA sequences3 a ∧
      sumOfPairs a = 30 ∧ staticScore root3 a = 15 := by
  sorry

theorem four_tip_static_witness :
    ∃ a : ExactAlignment.Matrix 4 DNA, validMSA sequences4 a ∧
      sumOfPairs a = 51 ∧
      staticScore (.fork (.fork (.tip 0) (.tip 1)) (.fork (.tip 2) (.tip 3))) a = 20 ∧
      staticScore (.fork (.fork (.tip 0) (.tip 2)) (.fork (.tip 1) (.tip 3))) a = 20 ∧
      staticScore bestQuartet a = 16 := by
  sorry

theorem three_tip_cherry_minimum (u v : Fin 3) (hne : u ≠ v) :
    let left := singletonProfile (sequences3 u)
    let right := singletonProfile (sequences3 v)
    (∃ cols, Trace left right cols ∧ traceCost cols = 9) ∧
      ∀ cols, Trace left right cols → 9 ≤ traceCost cols := by
  sorry

theorem three_tip_downpass (t : TaxonTree 3) (ht : usesAllLabels t) :
    (∃ p, DownPass sequences3 t p 16) ∧
      ∀ p k, DownPass sequences3 t p k → k = 16 := by
  sorry

theorem four_tip_downpass_lower (t : TaxonTree 4) (ht : usesAllLabels t)
    (p : Profile) (k : ℕ) (h : DownPass sequences4 t p k) : 17 ≤ k := by
  sorry

end ExactAlignmentChallenge
