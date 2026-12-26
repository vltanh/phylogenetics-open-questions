module

public import Rogers.ClosedForms
import all Rogers.Defs
import all Rogers.Branching

@[expose] public noncomputable section
namespace Rogers
open Filter Topology
open scoped BigOperators

theorem j_eq_additive (t : Tree) : (t.j : ℝ) = t.additiveScore rogersToll := by
  induction t with
  | leaf => norm_num [Tree.j, Tree.additiveScore]
  | fork l r hl hr =>
    by_cases he : l.size = r.size <;> simp [Tree.j, Tree.additiveScore, rogersToll, he, hl, hr]

private theorem rogers_mean (M : Model) (n : ℕ) : mean M n = additiveMean M rogersToll n :=
  average_congr M n (fun t _ => j_eq_additive t)

private theorem rogers_variance (M : Model) (n : ℕ) : variance M n = additiveVariance M rogersToll n := by
  rw [variance, additiveVariance, rogers_mean]
  exact average_congr M n (fun t _ => by rw [j_eq_additive])

theorem finiteMeanClades (M : Model) (n : ℕ) (hn : 1≤n) :
    mean M n = cladeSum M n (additiveRootMean M rogersToll) := by
  rw [rogers_mean, mean_clade_formula_of_counts M rogersToll n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]

theorem finiteVarianceClades (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n = cladeSum M n (additiveRootVariance M rogersToll) := by
  rw [rogers_variance, variance_clade_formula_of_counts M rogersToll n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : stairsMean M n = mean M n / (n-1 : ℕ) ∧ stairsVar M n = variance M n / ((n-1 : ℕ) : ℝ)^2 := by
  have hmean : stairsMean M n = mean M n / (n-1 : ℕ) := by
    unfold stairsMean mean
    rw [div_eq_inv_mul, ← average_mul]
    apply average_congr M n
    intro t ht
    rw [Tree.stairs, size_of_mem_allTrees ht, div_eq_inv_mul]
  refine ⟨hmean, ?_⟩
  unfold stairsVar variance
  rw [div_eq_inv_mul, ← average_mul]
  apply average_congr M n
  intro t ht
  rw [Tree.stairs, size_of_mem_allTrees ht, hmean, ← sub_div, div_pow, div_eq_inv_mul]

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ variance .yule n ∧ (1/20 : ℝ)*n ≤ variance .uniform n := by
  have hs : Symmetric rogersToll := fun i j => by simp [rogersToll, eq_comm]
  have hz : ∀ i, rogersToll i i = 0 := by simp [rogersToll]
  have hy := yule_linear_bound rogersToll hs hz n hn
  have hp := pda_linear_bound rogersToll hs hz n hn
  norm_num [rogersToll] at hy hp
  exact ⟨by rw [rogers_variance]; linarith, by rw [rogers_variance]; linarith⟩

theorem centerOrder : alpha .yule < 2/3 ∧ (2/3 : ℝ) < alpha .uniform := by
  constructor
  · unfold alpha
    linarith [Real.log_two_gt_d9]
  · change _ < 2 - 4 / Real.pi
    have hp : 4 / Real.pi < (4 : ℝ) / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
    linarith

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : thresholdGap M n gap) :
    error M n ≤ stairsVar M n / gap^2 := by
  classical
  unfold error stairsVar
  rw [div_eq_inv_mul (average M n _) (gap^2), ← average_mul]
  simp only [average_as_mass]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by unfold mass; positivity)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hg)).2
  cases M with
  | yule =>
    change stairsMean .yule n + gap ≤ 2/3 at hgap
    by_cases ht : t.stairs ≤ 2/3
    · simpa [ht] using sq_nonneg (t.stairs - stairsMean .yule n)
    · have h : gap ≤ t.stairs - stairsMean .yule n := by linarith
      have hs : gap^2 ≤ (t.stairs - stairsMean .yule n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ t.stairs - stairsMean .yule n + gap by linarith)]
      simpa [ht] using hs
  | uniform =>
    change 2/3 + gap ≤ stairsMean .uniform n at hgap
    by_cases ht : t.stairs ≤ 2/3
    · have h : gap ≤ stairsMean .uniform n - t.stairs := by linarith
      have hs : gap^2 ≤ (t.stairs - stairsMean .uniform n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ stairsMean .uniform n - t.stairs + gap by linarith)]
      simpa [not_lt_of_ge ht] using hs
    · simpa [lt_of_not_ge ht] using sq_nonneg (t.stairs - stairsMean .uniform n)

theorem limitingVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    limitVarianceFloor M ≤ v := by
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
  cases M with
  | yule => exact (finiteLowerBound n hn).1
  | uniform => exact (finiteLowerBound n hn).2

theorem thresholdError_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (stairsMean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * stairsVar M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  obtain ⟨gap, hg, he⟩ : ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ n in atTop, thresholdGap M n gap := by
    cases M with
    | yule =>
      have h := centerOrder.1
      refine ⟨(2/3-alpha .yule)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).2 ((2/3+alpha .yule)/2) (by linarith)] with n hn
      unfold thresholdGap
      linarith
    | uniform =>
      have h := centerOrder.2
      refine ⟨(alpha .uniform-2/3)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).1 ((2/3+alpha .uniform)/2) (by linarith)] with n hn
      unfold thresholdGap
      linarith
  let B := max 1 (v+1)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B/gap^2, by positivity, ?_⟩
  filter_upwards [he, (tendsto_order.mp hv).2 B (by dsimp [B]; linarith [le_max_right (1 : ℝ) (v+1)]),
    eventually_ge_atTop (1 : ℕ)] with n hn hvar hp
  have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    error M n ≤ stairsVar M n / gap^2 := error_le_variance M n gap hg hn
    _ ≤ (B / n) / gap^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (le_div_iff₀ hp').mpr (by simpa [mul_comm] using hvar.le)
    _ = B / gap^2 / n := by ring

end Rogers
