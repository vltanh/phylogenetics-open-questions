import KmerOverlap.LimitDefs

open scoped BigOperators Topology
open Filter

namespace KmerOverlap

variable {A I : Type} {v v₀ v₁ : ℕ}

theorem retained_counts_determine_full [DecidableEq A] (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hp : xs.take h = ys.take h) (hs : lastColumns h xs = lastColumns h ys)
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h + 1) xs = listCounts (h + 1) ys := by
  sorry

theorem unit_change_blocks [Fintype A] [DecidableEq A] [DecidableEq I] (a : A) (h : ℕ) :
    ∃ (base : List (Column A I)) (change : I × FreeWord A a h → List (Column A I)),
      base.length = h + (2 * h + 1) * Fintype.card (FreeWord A a h) ∧
      ∀ j, (change j).length = base.length ∧
        (change j).take h = base.take h ∧
        lastColumns h (change j) = lastColumns h base ∧
        ∀ (before after : List (Column A I)) (k : I × FreeWord A a h),
          retainedCount a h (before ++ change j ++ after) k =
            retainedCount a h (before ++ base ++ after) k +
              (if k = j then 1 else 0) := by
  classical
  sorry

theorem common_marginals_overlap [Fintype A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (p q : Column A I → ℝ)
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (heq : ∀ i a, marginal p i a = marginal q i a)
    (k : ℕ) (hk : 0 < k) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, countTV p q m k ≤ 1 - eta := by
  sorry

theorem common_marginals_contiguous [Fintype A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (p q : Column A I → ℝ)
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (heq : ∀ i a, marginal p i a = marginal q i a)
    (k : ℕ) (hk : 0 < k) :
    CountContiguous p q k := by
  sorry

theorem differing_marginals_separate [Fintype A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (p q : Column A I → ℝ)
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (hne : ∃ i a, marginal p i a ≠ marginal q i a)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m => countTV p q m k) atTop (𝓝 1) := by
  sorry

theorem tree_column_law [Fintype A] [Fintype I]
    (pi : A → ℝ) (hp : ∀ a, 0 < pi a) (hn : ∑ a, pi a = 1)
    (tree : StationaryTree A I v) (hs : HasStationaryLaw pi tree) :
    PositiveLaw (treeColumnLaw pi tree) ∧
      ∀ i a, marginal (treeColumnLaw pi tree) i a = pi a := by
  sorry

theorem stationary_trees_overlap [Fintype A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A)
    (pi : A → ℝ) (hp : ∀ a, 0 < pi a) (hn : ∑ a, pi a = 1)
    (tree₀ : StationaryTree A I v₀) (tree₁ : StationaryTree A I v₁)
    (hs₀ : HasStationaryLaw pi tree₀) (hs₁ : HasStationaryLaw pi tree₁)
    (k : ℕ) (hk : 0 < k) :
    (∃ eta : ℝ, 0 < eta ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      countTV (treeColumnLaw pi tree₀) (treeColumnLaw pi tree₁) m k ≤ 1 - eta) ∧
    CountContiguous (treeColumnLaw pi tree₀) (treeColumnLaw pi tree₁) k := by
  sorry

theorem jc_trees_overlap [Fintype I] [Nonempty I]
    (tree₀ : StationaryTree (Fin 4) I v₀) (tree₁ : StationaryTree (Fin 4) I v₁)
    (t₀ : Fin v₀ → ℝ) (t₁ : Fin v₁ → ℝ)
    (ht₀ : ∀ e, 0 < t₀ e) (ht₁ : ∀ e, 0 < t₁ e)
    (he₀ : ∀ e a b, tree₀.transition e a b = jcTransition (t₀ e) a b)
    (he₁ : ∀ e a b, tree₁.transition e a b = jcTransition (t₁ e) a b)
    (k : ℕ) (hk : 0 < k) :
    (∃ eta : ℝ, 0 < eta ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      countTV (treeColumnLaw (fun _ => 1 / 4) tree₀)
        (treeColumnLaw (fun _ => 1 / 4) tree₁) m k ≤ 1 - eta) ∧
    CountContiguous (treeColumnLaw (fun _ => 1 / 4) tree₀)
      (treeColumnLaw (fun _ => 1 / 4) tree₁) k := by
  sorry


theorem jc_testing_error_bound [Fintype I] [Nonempty I]
    (tree₀ : StationaryTree (Fin 4) I v₀) (tree₁ : StationaryTree (Fin 4) I v₁)
    (t₀ : Fin v₀ → ℝ) (t₁ : Fin v₁ → ℝ)
    (ht₀ : ∀ e, 0 < t₀ e) (ht₁ : ∀ e, 0 < t₁ e)
    (he₀ : ∀ e a b, tree₀.transition e a b = jcTransition (t₀ e) a b)
    (he₁ : ∀ e a b, tree₁.transition e a b = jcTransition (t₁ e) a b)
    (k : ℕ) (hk : 0 < k) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ g : Counts (Fin 4) I k → ℝ, (∀ c, 0 ≤ g c ∧ g c ≤ 1) →
        eta ≤ expectedDecision (treeColumnLaw (fun _ => 1 / 4) tree₀) m k g +
          expectedDecision (treeColumnLaw (fun _ => 1 / 4) tree₁) m k (fun c => 1 - g c) := by
  sorry


section ExactLimit

variable [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

/-- At known length the count-derived flow is the signed endpoint imbalance. -/
theorem count_flow_is_imbalance (h : ℕ) (xs : List (Column A I)) (hlen : h ≤ xs.length) :
    countDelta (listCounts (h + 1) xs) = endpointsDelta h xs := by
  sorry

/-- Free coordinates and flow determine full counts on a fixed-length alignment. -/
theorem retained_and_flow_determine_counts (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hFlow : countDelta (listCounts (h+1) xs) = countDelta (listCounts (h+1) ys))
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h+1) xs = listCounts (h+1) ys := by
  sorry

/-- The limiting free-coordinate covariance is nonsingular at full support. -/
theorem limiting_covariance_positive [Nonempty I] (p : Column A I → ℝ)
    (hp : PositiveLaw p) (size : 2 ≤ Fintype.card A) (a : A) (h : ℕ) :
    (limitingCov p a h).PosDef := by
  sorry

/-- Gaussian densities weighted by the true observable flow classes give the TV limit. -/
theorem exact_count_tv_limit [Nonempty I] (p q : Column A I → ℝ) (a : A) (h : ℕ)
    (hp : PositiveLaw p) (hq : PositiveLaw q) (size : 2 ≤ Fintype.card A)
    (common : ∀ i b, marginal p i b = marginal q i b) :
    Tendsto (fun m => countTV p q m (h+1)) atTop (𝓝 (exactTV p q a h)) := by
  sorry

/-- Three pairwise distinct contexts per row recover each endpoint weight from edge products. -/
theorem imbalance_identifies_column [Nonempty I]
    (p q : Column A I → ℝ) {h : ℕ}
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (threeContexts : 3 ≤ Fintype.card (Fin h → A))
    (equal : ∀ d : Imbalance A I h, imbalanceLaw p d = imbalanceLaw q d) : p = q := by
  sorry

end ExactLimit

end KmerOverlap
