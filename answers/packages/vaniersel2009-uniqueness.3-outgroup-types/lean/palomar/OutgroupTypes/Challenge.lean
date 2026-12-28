module

public import OutgroupTypes.Defs

@[expose] public section

set_option autoImplicit false

namespace OutgroupTypes

open scoped BigOperators

theorem compatible_iff_coefficients {α ι : Type*} (w : Finset α → α → ℕ)
    (classOf : α → ι) :
    Compatible w classOf ↔ ∃ coefficient : Finset α → ι → ℕ,
      ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p → w p c = coefficient p (classOf c) := by
  sorry

theorem crossing_eq_profile {α ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : Finset α → α → ℕ) (classOf : α → ι) (coefficient : Finset α → ι → ℕ)
    (h : ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p →
      w p c = coefficient p (classOf c)) (a b : Finset α) (hab : Disjoint a b) :
    crossing w a b = ∑ i, profile classOf b i * pairSum coefficient a i := by
  sorry

theorem split_score_eq_profiles {α ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : Finset α → α → ℕ) (classOf : α → ι) (coefficient : Finset α → ι → ℕ)
    (h : ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p →
      w p c = coefficient p (classOf c)) (a b : Finset α) (hab : Disjoint a b)
    (best : Finset α → ℕ) :
    best a + best b + crossing w a b + crossing w b a =
      best a + (∑ i, profile classOf b i * pairSum coefficient a i) +
      (best b + ∑ i, profile classOf a i * pairSum coefficient b i) := by
  sorry

theorem profiles_of_covered_union_disjoint {α ι : Type*} [DecidableEq α]
    [DecidableEq ι] [Fintype ι] (classOf : α → ι) (a b s : Finset α)
    (hu : a ∪ b = s) (hp : ∀ i, profile classOf a i + profile classOf b i = profile classOf s i) :
    Disjoint a b := by
  sorry

theorem zeta_cover_product {α R : Type*} [DecidableEq α] [Semiring R]
    (f g : Finset α → R) (s : Finset α) :
    zeta (coverProduct f g) s = zeta f s * zeta g s := by
  sorry

theorem zeta_injective {α R : Type*} [DecidableEq α] [AddCancelCommMonoid R] :
    Function.Injective (zeta : (Finset α → R) → (Finset α → R)) := by
  sorry

theorem score_digit_bounds {ι : Type*} (candidates : Finset ι)
    (base maximum : ℕ) (scores : ι → ℕ)
    (hbase : candidates.card < base)
    (hmaximum : ∀ i ∈ candidates, scores i ≤ maximum)
    (hattained : ∃ i ∈ candidates, scores i = maximum) :
    base ^ maximum ≤ ∑ i ∈ candidates, base ^ scores i ∧
      (∑ i ∈ candidates, base ^ scores i) < base ^ (maximum + 1) := by
  sorry

end OutgroupTypes
