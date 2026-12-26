import MinRSIE.Main

open scoped BigOperators

namespace MinRSIEChallenge
open MinRSIE
noncomputable section
attribute [local instance] Classical.propDecidable

theorem degree_rigidity {c r : ℕ} (N q : ℕ) (w : Weights c r) (p : Plan c r)
    (hq : q ≤ N) (hc : Covers p) :
    encodedDegree N w p = (N + 1) * c + q ↔
      ExactPartition p ∧ totalCost w p = q := by
  exact MinRSIE.degree_rigidity N q w p hq hc

theorem signedPolynomial_eq_covers {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) :
    signedPolynomial N F w =
      ∑ p : Plan c r,
        if Covers p ∧ Allowed F p then Polynomial.X ^ encodedDegree N w p else 0 := by
  exact MinRSIE.signedPolynomial_eq_covers N F w

theorem coefficient_eq_count {c r : ℕ} (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    (signedPolynomial N F w).coeff ((N + 1) * c + q) =
      ((Finset.univ.filter (Good F w q)).card : ℤ) := by
  exact MinRSIE.coefficient_eq_count N q F w hq

theorem coefficient_pos_iff {c r : ℕ} (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    0 < (signedPolynomial N F w).coeff ((N + 1) * c + q) ↔
      ∃ p : Plan c r, Good F w q p := by
  exact MinRSIE.coefficient_pos_iff N q F w hq

theorem algebraicCosts_eq_feasibleCosts {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) : algebraicCosts N F w = feasibleCosts N F w := by
  exact MinRSIE.algebraicCosts_eq_feasibleCosts N F w

theorem witness_split_iff {c r : ℕ} (F : Families c r) (w : Weights c r)
    (q : ℕ) (j : Fin r) (x : Fin c) :
    (∃ p : Plan c r, Good F w q p) ↔
      (∃ p : Plan c r, Good (refine F j x true) w q p) ∨
      (∃ p : Plan c r, Good (refine F j x false) w q p) := by
  exact MinRSIE.witness_split_iff F w q j x

theorem component_card_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (C : Finset (Finset α))
    (hsub : ∀ B ∈ C, B ⊆ S)
    (hsize : ∀ B ∈ C, 2 ≤ B.card)
    (hdisj : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → Disjoint B D) :
    2 * C.card ≤ S.card := by
  exact MinRSIE.component_card_bound S C hsub hsize hdisj

theorem componentWork_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ)
    (h : ∀ S ∈ U.powerset, 2 * c S ≤ S.card) :
    componentWork U c ≤ (1 + Real.sqrt 2) ^ U.card := by
  exact MinRSIE.componentWork_bound U c h

theorem permittedBlocks_full_iff {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (hc : 0 < c) :
    Finset.univ ∈ permittedBlocks S blocks ↔
      mergeBlocks blocks Finset.univ ⊂ S := by
  exact MinRSIE.permittedBlocks_full_iff S blocks hc

end
end MinRSIEChallenge
