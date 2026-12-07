module

public import KmerOverlap.LimitDefs

set_option autoImplicit false

public section

namespace KmerOverlap

open scoped BigOperators
variable {A I : Type} {h : ℕ}

theorem retained_and_flow_determine_counts [Fintype A] [DecidableEq A] (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hFlow : countDelta (listCounts (h+1) xs) = countDelta (listCounts (h+1) ys))
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h+1) xs = listCounts (h+1) ys := by
  sorry

theorem jc_transition_positive {t : ℝ} (ht : 0 < t) (a b : Fin 4) :
    0 < jcTransition t a b := by
  sorry

theorem jc_transition_normalized (t : ℝ) (a : Fin 4) :
    (∑ b, jcTransition t a b) = 1 := by
  sorry

theorem jc_transition_stationary (t : ℝ) (b : Fin 4) :
    (∑ a : Fin 4, (1 / 4 : ℝ) * jcTransition t a b) = 1 / 4 := by
  sorry

theorem count_flow_is_imbalance [Fintype A] [DecidableEq A] (h : ℕ)
    (xs : List (Column A I)) (hlen : h ≤ xs.length) :
    countDelta (listCounts (h + 1) xs) = endpointsDelta h xs := by
  sorry

theorem retained_counts_determine_full [Fintype A] [DecidableEq A] (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hstart : xs.take h = ys.take h) (hfinish : lastColumns h xs = lastColumns h ys)
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h + 1) xs = listCounts (h + 1) ys := by
  sorry

theorem imbalance_mass_of_distinct_contexts [Fintype A] [Fintype I] [DecidableEq A]
    (p : Column A I → ℝ) (s t : Context A I h) (different : ∀ i, s i ≠ t i) :
    imbalanceLaw p (contextDelta s t) = contextMass p s * contextMass p t := by
  sorry

theorem imbalance_identifies_column [Fintype A] [Fintype I] [DecidableEq A] [Nonempty I]
    (p q : Column A I → ℝ) {h : ℕ}
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (threeContexts : 3 ≤ Fintype.card (Fin h → A))
    (equal : ∀ d : Imbalance A I h, imbalanceLaw p d = imbalanceLaw q d) : p = q := by
  sorry

end KmerOverlap
