module

public import QuartetSpanning.Defs

@[expose] public section

set_option autoImplicit false

namespace QuartetSpanning

open scoped BigOperators

theorem crossing_iff_no_strict_quartet (cross alternate₁ alternate₂ : ℝ)
    (h : treeFourPoint cross alternate₁ alternate₂) :
    (alternate₁ ≤ cross ∧ alternate₂ ≤ cross) ↔
      ¬ strictResolved cross alternate₁ alternate₂ := by
  sorry

theorem greedy_iff_intervals {α : Type*} (g : α → α → ℝ)
    (s : Finset α) (p : List α) (hs : weightSymmetric g)
    (hu : similarityUltrametric g s) (hp : pathOn s p) :
    greedy g p ↔ thresholdIntervals g p := by
  sorry

theorem triple_greedy_max_iff {α : Type*} (g : α → α → ℝ) (s : Finset α)
    (hs : weightSymmetric g) :
    similarityUltrametric g s ↔ allGreedyTriplesMax g s := by
  sorry

theorem stable_greedy {α : Type*} (d d₀ : α → α → ℝ) (s : Finset α) (r : α)
    (p : List α) (eps gap : ℝ) (_hr : r ∉ s) (hp : pathOn s p)
    (hgap : strictGaps (anchored d₀ r) s gap)
    (herr : ∀ x y : α, |d x y - d₀ x y| ≤ eps)
    (hsmall : eps < gap / 2) (hg : greedy (anchored d r) p) :
    greedy (anchored d₀ r) p := by
  sorry

theorem nearest_region_cut {α : Type*} (d : α → α → ℝ) (side : α → Prop)
    (u v a b : α)
    (hleft : ∀ x, side x → d a u ≤ d x u)
    (hright : ∀ y, ¬ side y → d v b ≤ d v y)
    (hedge : d a b = d a u + d u v + d v b)
    (hpath : ∀ x y, side x → ¬ side y → d x y = d x u + d u v + d v y) :
    ∀ x y, side x → ¬ side y → d a b ≤ d x y := by
  sorry

end QuartetSpanning
