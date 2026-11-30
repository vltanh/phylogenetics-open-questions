import WeightedConversion.Optimal

namespace WeightedConversion
open Tree History

@[simp] theorem comb_size (k : ℕ) : (comb k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comb, Tree.size, ih]; omega

@[simp] theorem comb_labels (k : ℕ) : (comb k).labels = Finset.range (k + 1) := by
  induction k with
  | zero => simp [comb, Tree.labels]
  | succ k ih =>
      simp only [comb, Tree.labels, ih]
      rw [Finset.union_singleton]
      exact (Finset.range_add_one (n := k + 1)).symm

@[simp] theorem comb_unique (k : ℕ) : (comb k).unique := by
  induction k with
  | zero => trivial
  | succ k ih =>
      refine ⟨ih, trivial, ?_⟩
      rw [comb_labels]
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hae : a = k + 1 := by simpa [Tree.labels] using hb
      subst a
      simp at ha

/-- Every positive discount for conversion defeats LCA completion on some
finite instance, however small the discount and whatever the loss cost. -/
theorem every_discount_fails (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (attainable (comb k) d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  have hgap : 0 < d - c := sub_pos.mpr hcd
  obtain ⟨k, hk⟩ := exists_nat_gt (d / (d - c))
  have hkgap : d < (k : ℝ) * (d - c) := (div_lt_iff₀ hgap).mp hk
  refine ⟨k, ?_, ?_⟩
  · simpa only [comb_size] using
      exact_optimum (comb k) (comb_unique k) d l c (le_trans hc (le_of_lt hcd)) hl hc
  · have h : d < ((comb k).size : ℝ) * (d - c) := by
      simp only [comb_size, Nat.cast_add, Nat.cast_one]
      nlinarith
    simpa only [comb_size] using (strict_improvement_iff (comb k) d c).2 h

/-- All three costs are strictly positive in this unbounded-gap family.
The LCA cost is `2k+3`; the exact optimum is `2`. -/
theorem positive_unbounded_gap (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (attainable (comb (2 * k + 2)) 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  dsimp only
  have hm : (0 : ℝ) < (2 * k + 3 : ℕ) := by positivity
  have hm2 : (2 : ℝ) ≤ (2 * k + 3 : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k + 3)
  have hc : (0 : ℝ) < 1 / (2 * k + 3 : ℕ) := one_div_pos.mpr hm
  have hmul : ((2 * k + 3 : ℕ) : ℝ) * (1 / (2 * k + 3 : ℕ)) = 1 := by
    field_simp [ne_of_gt hm]
  refine ⟨hc, ?_, ?_⟩
  · have h := exact_optimum (comb (2 * k + 2)) (comb_unique _) 1 1
      (1 / (2 * k + 3 : ℕ)) (by norm_num) (by norm_num) (le_of_lt hc)
    have hs : (comb (2 * k + 2)).size = 2 * k + 3 := by simp; omega
    simpa only [hs, mul_one, hmul, one_add_one_eq_two, min_eq_right hm2] using h
  · rw [baseline_cost, comb_size]
    push_cast
    nlinarith

/-- Fixed zero conversion cost already makes the LCA/optimum ratio equal to
the number of taxa, for every binary species-tree shape. -/
theorem zero_conversion_optimum (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (attainable S 1 l 0) 1 := by
  have hn : 1 ≤ S.size := by have := size_pos S; omega
  have hm : (1 : ℝ) ≤ S.size := by exact_mod_cast hn
  have h := exact_optimum S hS 1 l 0 (by norm_num) hl (by norm_num)
  simpa only [mul_one, mul_zero, add_zero, min_eq_right hm] using h

/-- The labelled caterpillars already witness the necessity of the boundary. -/
theorem uniform_comb_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ k : ℕ, IsLeast (attainable (comb k) d l c) ((k + 1 : ℕ) * d)) ↔ d ≤ c := by
  constructor
  · intro h
    by_contra hdc
    obtain ⟨k, hmin, hbad⟩ := every_discount_fails d l c hc (lt_of_not_ge hdc) hl
    have hle := (h k).2 hmin.1
    exact (not_le_of_gt hbad) hle
  · intro hdc k
    have hm : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    have hprod := mul_nonneg hm (sub_nonneg.mpr hdc)
    have hle : ((k + 1 : ℕ) : ℝ) * d ≤ d + (k + 1 : ℕ) * c := by nlinarith
    have h := exact_optimum (comb k) (comb_unique k) d l c hd hl hc
    simpa only [comb_size, min_eq_left hle] using h

/-- The conversion/duplication boundary is exact for uniform LCA optimality
on all binary species-tree shapes with distinct taxon labels. -/
theorem uniform_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (attainable S d l c) (S.size * d)) ↔ d ≤ c := by
  constructor
  · intro h
    apply (uniform_comb_lca_iff d l c hd hl hc).1
    intro k
    simpa only [comb_size] using h (comb k) (comb_unique k)
  · intro hdc S hS
    have hm : (0 : ℝ) ≤ S.size := Nat.cast_nonneg _
    have hprod := mul_nonneg hm (sub_nonneg.mpr hdc)
    have hle : (S.size : ℝ) * d ≤ d + S.size * c := by nlinarith
    simpa only [min_eq_left hle] using exact_optimum S hS d l c hd hl hc

end WeightedConversion
