module

public import HaplotypeRounding.Defs

public section

namespace HaplotypeRounding

open scoped BigOperators

variable {m : ℕ}

theorem complement_matching (g : Genotype m) :
    (∀ e ∈ pairs g, e.1 ≠ e.2) ∧
    ∀ e ∈ pairs g, ∀ f ∈ pairs g, e ≠ f → disjointEnds e f := by
  sorry

theorem row_failure_bound {M : ℕ} (hM : 0 < (M : ℝ)) (a : ℝ) (ha : 0 ≤ a)
    (y p q : Fin M → ℝ)
    (hy : ∀ i, 0 ≤ y i) (sumY : ∑ i, y i = 1)
    (hp : ∀ i, min 1 (a * y i) ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, min 1 (a * y i) ≤ q i ∧ q i ≤ 1) :
    (∏ i, (1 - p i * q i)) + (∏ i, ((1 - p i) * (1 - q i))) ≤ phi M a := by
  sorry

theorem conditional_repair (p before without withVertex : ℝ)
    (probability : 0 ≤ p ∧ p ≤ 1)
    (expectation : before = (1 - p) * without + p * withVertex) :
    without ≤ before ∨ withVertex ≤ before := by
  sorry

theorem combined_bound (t n L opt a B failure size : ℝ)
    (forcedNonneg : 0 ≤ t) (scaleAtLeastOne : 1 ≤ a) (lpLower : L ≤ opt)
    (densityBound : n ≤ B * opt) (failureNonneg : 0 ≤ failure)
    (budget : size ≤ t + a * (L - t) + n * failure) :
    size ≤ (a + B * failure) * opt := by
  sorry

theorem hard_case_bound (size opt : ℝ) (h : size ≤ (2 + density 3 * phi 8 2) * opt) :
    size ≤ (28906587241 : ℝ) / 8589934592 * opt := by
  sorry

theorem compatible_group_budget (C : Finset (Genotype m)) (good : compatible C) :
    ∃ H : Finset (Haplotype m), feasible C H ∧ H.card ≤ C.card + 1 := by
  sorry

theorem split_largest_group (G : Finset (Genotype m)) (ell : ℕ)
    (hCol : colBound G ell) (hn : ell + 1 < G.card) (i : Fin m)
    (has0 : ∃ g ∈ G, g i = 0) (has1 : ∃ g ∈ G, g i = 1) :
    (∀ C ⊆ G, compatible C → C ⊆ side G i false ∨ C ⊆ side G i true) ∧
    (side G i false).card < G.card ∧ (side G i true).card < G.card ∧
    measure ell (side G i false) + measure ell (side G i true) ≤ measure ell G := by
  sorry

theorem grouping_bound (t n groups opt B H T size : ℝ) (positiveT : 0 < T)
    (densityBound : n ≤ B * opt)
    (groupCount : groups ≤ n / T + opt * (H - 1) / 2)
    (sizeBound : size ≤ t + n + groups) :
    size ≤ t + ((1 + 1 / T) * B + (H - 1) / 2) * opt := by
  sorry

end HaplotypeRounding
