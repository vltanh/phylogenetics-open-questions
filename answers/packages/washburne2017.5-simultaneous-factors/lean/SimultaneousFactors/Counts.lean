import SimultaneousFactors.Graph

noncomputable section
open scoped BigOperators

namespace SimultaneousFactors

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

lemma within_affine (x : ι → κ → ℝ) (S : Finset ι) (a : ℝ) (b : κ → ℝ) :
    within (fun i j => a * x i j + b j) S = a ^ 2 * within x S := by
  simp only [within, energy, potential, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact affine_coordinate (fun i => x i j) S a (b j)

lemma within_paired (x : ι → κ → ℝ) (S : Finset ι) :
    within (pairedLog x) S = 2 * (Real.log 2) ^ 2 * within x S := by
  have hp : within (pairedLog x) S =
      within (fun i j => Real.log 2 * (1 - x i j)) S +
      within (fun i j => Real.log 2 * x i j) S := by
    simp only [within, energy, potential, pairedLog, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    ring
  have hc : (fun i j => Real.log 2 * (1 - x i j)) =
      (fun i j => -(Real.log 2) * x i j + Real.log 2) := by
    funext i j
    ring
  have hl := within_affine x S (Real.log 2) (fun _ => 0)
  simp only [add_zero] at hl
  rw [hp, hc, within_affine, hl]
  ring

theorem star_translation (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U)
    (b : κ → ℝ) :
    starGain (fun i j => x i j + b j) U R = starGain x U R := by
  have ht (S : Finset ι) : within (fun i j => x i j + b j) S = within x S := by
    simpa using within_affine x S 1 b
  rw [star_scatter_identity _ _ _ hR, star_scatter_identity _ _ _ hR, ht, ht]

theorem row_normalization (X : ι → κ → ℝ) (s : κ → ℝ)
    (hX : ∀ i j, 0 < X i j) (hs : ∀ j, 0 < s j)
    (U R : Finset ι) (hR : R ⊆ U) :
    starGain (fun i j => Real.log (X i j / s j)) U R =
      starGain (fun i j => Real.log (X i j)) U R := by
  have he : (fun i j => Real.log (X i j / s j)) =
      (fun i j => Real.log (X i j) + -Real.log (s j)) := by
    funext i j
    rw [Real.log_div (ne_of_gt (hX i j)) (ne_of_gt (hs j))]
    ring
  rw [he]
  exact star_translation _ U R hR _

/-- Theorem 5 (`thm:counts`): paired binary rows realize the objective with positive counts. -/
theorem paired_star_gain (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain (pairedLog x) U R = 2 * (Real.log 2) ^ 2 * starGain x U R := by
  rw [star_scatter_identity _ _ _ hR, star_scatter_identity _ _ _ hR,
    within_paired, within_paired]
  ring

theorem paired_counts_exact (x : ι → κ → ℝ)
    (hx : ∀ i j, x i j = 0 ∨ x i j = 1) (i : ι) (j : Bool × κ) :
    (pairedCounts x i j = 1 ∨ pairedCounts x i j = 2) ∧
    Real.log (pairedCounts x i j) = pairedLog x i j := by
  rcases j with ⟨b, j⟩
  rcases hx i j with h | h <;> cases b <;>
    simp [pairedCounts, pairedLog, h]

theorem paired_balance_zero_mean (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (j : κ) :
    balance (pairedLog x) A B (true, j) + balance (pairedLog x) A B (false, j) = 0 := by
  have ha : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hb : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
  simp only [balance, pairedLog, if_true, Bool.false_eq_true, if_false,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  field_simp <;> ring

lemma zero_sum_intercept_optimal (y : κ → ℝ) (hy : ∑ j, y j = 0) (c : ℝ) :
    rss y (fun _ => 0) ≤ rss y (fun _ => c) := by
  have he : rss y (fun _ => c) = (∑ j, (y j) ^ 2) + Fintype.card κ * c ^ 2 := by
    unfold rss
    calc
      _ = ∑ j, ((y j) ^ 2 - (2 * c) * y j + c ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hy]
  rw [he]
  simp only [rss, sub_zero]
  have h : 0 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by positivity
  linarith

/-- Theorem 5 (`thm:counts`), explicit least-squares bridge: the displayed
null and saturated fits minimize their residual sums of squares, and their
deviance reduction is the squared ILR gain. -/
theorem paired_regression_gain (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ c : ℝ, rss (balance (pairedLog x) A B) (fun _ => 0) ≤
      rss (balance (pairedLog x) A B) (fun _ => c)) ∧
    (∀ fitted : Bool × κ → ℝ,
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) ≤
      rss (balance (pairedLog x) A B) fitted) ∧
    rss (balance (pairedLog x) A B) (fun _ => 0) -
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) =
      gain (pairedLog x) A B := by
  have hy : (∑ j : Bool × κ, balance (pairedLog x) A B j) = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp_rw [paired_balance_zero_mean x A B hA hB]
    simp
  refine ⟨fun c => zero_sum_intercept_optimal _ hy c, ?_, ?_⟩
  · intro fitted
    simp only [rss, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact Finset.sum_nonneg fun j hj => sq_nonneg _
  · simpa [rss] using balance_gain (pairedLog x) A B

section Graph

variable [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 5 (`thm:counts`): the reduction is realized by a `4 n²`-sample count table. -/
theorem positive_count_clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      2 * (Real.log 2) ^ 2 * graphThreshold G r ≤
        starGain (fun i j => Real.log (pairedCounts (graphFeatures G) i j)) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  have hdata : (fun i j => Real.log (pairedCounts (graphFeatures G) i j)) =
      pairedLog (graphFeatures G) := by
    funext i j
    exact (paired_counts_exact _ (graphFeatures_binary G) i j).2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 < 2 * (Real.log 2) ^ 2 := by positivity
  rw [hdata]
  simp_rw [paired_star_gain _ _ _ (Finset.subset_univ _), mul_le_mul_iff_right₀ hs]
  exact clique_reduction G r hr

theorem count_table_size :
    Fintype.card (Bool × (Bool × (ι × ι))) = 4 * (Fintype.card ι) ^ 2 := by
  simp [Fintype.card_prod]
  ring

end Graph
end SimultaneousFactors
