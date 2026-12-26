import GraftLift.Defs

noncomputable section

set_option autoImplicit false

namespace GraftLiftChallenge

open GraftLift

theorem chain_rule {X Y : Type} [Fintype X] [Fintype Y]
    (D Q : Law (X × Y)) (hD : Positive D) (hQ : Positive Q) :
    score D Q = score (marginal D) (marginal Q) -
      conditionalEntropy D - conditionalLoss D (conditional Q) := by
  sorry

theorem conditional_lift {X Y : Type} [Fintype X] [Fintype Y]
    (D : Law (X × Y)) (Q₀ : Bool → Law X) (K : Bool → X → Law Y)
    (competitor : Law (X × Y) → Prop) (u g : ℝ)
    (hD : Positive D) (hQ₀ : ∀ i, Positive (Q₀ i))
    (hK : ∀ i x, Positive (K i x) ∧ IsLaw (K i x))
    (hMargin : 0 < g) (hPeak : ∀ i, u + g ≤ score (marginal D) (Q₀ i))
    (hOther : ∀ Q, competitor Q → score (marginal D) (marginal Q) ≤ u)
    (hLoss : ∀ i, conditionalLoss D (K i) < g) :
    (∀ i, u - conditionalEntropy D < score D (attach (Q₀ i) (K i))) ∧
      ∀ Q, competitor Q → Positive Q → score D Q ≤ u - conditionalEntropy D := by
  sorry

theorem channel_cost (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2) (b : Bool) :
    kl (bsc p b) (fun _ => 1 / 2) = Real.log 2 - binaryEntropy p ∧
      Real.log 2 - binaryEntropy p ≤ (1 - 2 * p)^2 := by
  sorry

theorem opposite_channel_cost (p : ℝ) (h₀ : 0 < p) (h₁ : p ≤ 1 / 2) (b : Bool) :
    kl (bsc p b) (bsc p (!b)) = flipCost p := by
  sorry

theorem weak_grafts {X W : Type} [Fintype X] [Fintype W] [DecidableEq X]
    {m : ℕ} {Y : Fin m → Type} [∀ j, Fintype (Y j)]
    (weight : Law W) (core : W → X) (component : W → Bool)
    (spin : W → Fin m → Bool) (p : Bool → Fin m → ℝ) (M : Channels Y)
    (hWeight : IsLaw weight)
    (hBalanced : ∀ i, (∑ w, if component w = i then weight w else 0) = 1 / 2)
    (hP : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1 / 2)
    (hM : ∀ j b, IsLaw (M j b))
    (hD : Positive (latentData weight core component spin p M)) :
    conditionalLoss (latentData weight core component spin p M)
      (fun _ => independentGraft M) ≤ weakBudget p ∧ weakBudget p ≤ squareBudget p := by
  sorry

theorem anchored_grafts {X W : Type} [Fintype X] [Fintype W] [DecidableEq X]
    {m : ℕ} {Y : Fin m → Type} [∀ j, Fintype (Y j)]
    (weight : Law W) (core : W → X) (component : W → Bool)
    (spin : W → Fin m → Bool) (anchor : X → Fin m → Bool)
    (r : Fin m → ℝ) (M : Channels Y)
    (hWeight : IsLaw weight)
    (hBalanced : ∀ i, (∑ w, if component w = i then weight w else 0) = 1 / 2)
    (hR : ∀ j, 0 < r j ∧ r j ≤ 1 / 2)
    (hM : ∀ j b, IsLaw (M j b))
    (hD : Positive (latentData weight core component spin (fun _ => r) M)) :
    conditionalLoss (latentData weight core component spin (fun _ => r) M)
      (anchoredGraft M r anchor) ≤ tipBudget weight core component spin anchor r := by
  sorry

theorem subpath_flip_le (ps qs : List ℝ)
    (hP : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2)
    (hQ : ∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1 / 2) :
    pathFlip qs ≤ pathFlip (ps ++ qs) := by
  sorry

end GraftLiftChallenge
