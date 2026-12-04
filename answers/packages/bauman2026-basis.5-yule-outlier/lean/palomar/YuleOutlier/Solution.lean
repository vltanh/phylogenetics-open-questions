import YuleOutlier.Model

open scoped BigOperators Matrix
open Filter Matrix

namespace YuleOutlierDraft
open YuleOutlier

theorem constant_scores_are_potentials (n : ℕ) (hn : 2 ≤ n)
    (w : ℕ → ℕ → ℝ) :
    (∃ c : ℝ, ∀ t ∈ shapes n, daughterScore w t = c) ↔
      ∃ g : ℕ → ℝ, g 1 = 0 ∧
        ∀ i j : ℕ, 0 < i → i ≤ j → i + j ≤ n →
          w i j = g (i + j) - g i - g j := by
  sorry

theorem full_daughter_rank (n : ℕ) (hn : 2 ≤ n) :
    (covariance n (daughterProfile n)).rank = (n / 2) * ((n + 1) / 2) - (n - 1) := by
  sorry

theorem full_clade_rank (n : ℕ) (hn : 2 ≤ n) :
    (covariance n (cladeProfile n)).rank = n - 3 := by
  sorry

theorem truncated_daughter_full_rank_iff (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    (covariance n (daughterProfile k)).rank = Fintype.card (DaughterIndex k) ↔
      k + 2 ≤ n := by
  sorry

theorem truncated_daughter_boundary_rank (k : ℕ) (hk : 2 ≤ k) :
    (covariance (k + 1) (daughterProfile k)).rank =
      Fintype.card (DaughterIndex k) - k / 2 := by
  sorry

theorem fixed_projection_chi_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : 2 ≤ k) (a : Matrix ι (DaughterIndex k) ℝ)
    (q : ℕ → Shape → ℝ)
    (hq : ∀ n ≥ 1, ∀ t ∈ shapes n, IsSquaredScore n (projected a) t (q n t))
    (x : ℝ) (hx : 0 < a.rank ∨ x ≠ 0) :
    Tendsto (fun n => probability n (fun t => q n t ≤ x))
      atTop (nhds (chiSquareCDF a.rank x)) := by
  sorry

theorem yule_normalizes (n : ℕ) (hn : 0 < n) : probability n (fun _ => True) = 1 := by
  sorry

theorem exact_profile_weight {d : ℕ} (b : Shape → Fin d → ℕ)
    (r : ℕ → ℕ → Fin d → ℕ)
    (hb : ∀ a c k, b (.fork a c) k = b a k + b c k + r (leaves a) (leaves c) k)
    (n : ℕ) (hn : 2 ≤ n) (x : Fin d → ℕ) :
    profileWeight b n x =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((n - 2).choose (i - 1) : ℝ) * weightedConvolution b r i (n - i) x := by
  sorry

theorem exact_upper_tail_valid (n : ℕ) (hn : 0 < n) (q : Shape → ℝ)
    (alpha : ℝ) (ha : alpha ∈ Set.Icc 0 1) :
    probability n (fun t => upperTail n q t ≤ alpha) ≤ alpha := by
  sorry

end YuleOutlierDraft
