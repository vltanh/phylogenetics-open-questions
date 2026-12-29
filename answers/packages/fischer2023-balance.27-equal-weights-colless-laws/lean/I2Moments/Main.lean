module

public import I2Moments.ClosedForms
public import I2Moments.CatalanLaw
import all I2Moments.Defs
import all I2Moments.Branching

public noncomputable section
namespace I2Moments
open Filter Topology
open scoped BigOperators

private theorem raw_eq_additive (t : Tree) : t.raw = t.additiveScore toll := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.raw, Tree.additiveScore, hl, hr]

private theorem raw_mean (M : Model) (n : ℕ) : m M n = additiveMean M toll n :=
  average_congr M n (fun t _ => raw_eq_additive t)

private theorem root_variance (M : Model) (n : ℕ) :
    rootVariance M n = additiveRootVariance M toll n := by
  simp only [rootVariance, additiveRootVariance, splitValue, raw_mean]

private theorem mean_scale (M : Model) (n : ℕ) : mean M n = m M n / (n-2 : ℕ) := by
  unfold mean m
  rw [div_eq_inv_mul, ← average_mul]
  apply average_congr M n
  intro t ht
  rw [Tree.index, size_of_mem_allTrees ht, div_eq_inv_mul]

private theorem variance_scale (M : Model) (n : ℕ) :
    variance M n = additiveVariance M toll n / ((n-2 : ℕ) : ℝ)^2 := by
  unfold variance additiveVariance
  rw [div_eq_inv_mul, ← average_mul]
  apply average_congr M n
  intro t ht
  rw [Tree.index, size_of_mem_allTrees ht, mean_scale, raw_mean, raw_eq_additive,
    ← sub_div, div_pow, div_eq_inv_mul]

theorem finiteMean (M : Model) (n : ℕ) (hn : 3≤n) : mean M n = cladeSum M n (rootMean M) / (n-2 : ℕ) := by
  rw [mean_scale, raw_mean, mean_clade_formula_of_counts M toll n (by omega) (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]
  rfl

theorem finiteVariance (M : Model) (n : ℕ) (hn : 3≤n) : variance M n = cladeSum M n (rootVariance M) / ((n-2 : ℕ) : ℝ)^2 := by
  rw [variance_scale, variance_clade_formula_of_counts M toll n (by omega) (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]
  rw [show rootVariance M = additiveRootVariance M toll from funext (root_variance M)]

theorem small (M : Model) (n : ℕ) (hn : 1≤n ∧ n≤2) : mean M n=0 ∧ variance M n=0 := by
  have hz : n-2 = 0 := by omega
  simp [mean_scale, variance_scale, hz]

private theorem toll_symmetric : Symmetric toll := by
  intro i j
  rw [toll, toll, Nat.add_comm j i, abs_sub_comm]

private theorem toll_diagonal (i : ℕ) : toll i i = 0 := by simp [toll]

theorem fourLeafBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .yule n ∧ (1/20 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .uniform n := by
  have hz : ((n-2 : ℕ) : ℝ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  simp only [variance_scale, mul_div_cancel₀ _ hz]
  have hy := yule_linear_bound toll toll_symmetric toll_diagonal n hn
  have hp := pda_linear_bound toll toll_symmetric toll_diagonal n hn
  norm_num [toll] at hy hp
  exact ⟨by linarith, by linarith⟩

private def splitNumerator (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, |2 * (i : ℝ) + 1 - m|

private theorem splitNumerator_step (m : ℕ) :
    splitNumerator (m+2) = splitNumerator m + 2 * ((m : ℝ) + 1) := by
  unfold splitNumerator
  rw [Finset.sum_range_succ _ (m+1), Finset.sum_range_succ' _ m]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero]
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hneg : 2 * (0 : ℝ) + 1 - ((m : ℝ) + 2) ≤ 0 := by linarith
  have hpos : 0 ≤ 2 * ((m : ℝ) + 1) + 1 - ((m : ℝ) + 2) := by linarith
  rw [abs_of_nonpos hneg, abs_of_nonneg hpos]
  have hsum : (∑ i ∈ Finset.range m, |2 * ((i : ℝ) + 1) + 1 - ((m : ℝ) + 2)|) =
      ∑ i ∈ Finset.range m, |2 * (i : ℝ) + 1 - m| := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  rw [hsum]
  ring

private theorem splitNumerator_even_odd (m : ℕ) :
    splitNumerator m = 2 * (↑(m/2 : ℕ) : ℝ) * ↑((m+1)/2 : ℕ) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [splitNumerator]
  | one => norm_num [splitNumerator]
  | more m ih _ =>
    have h : (m/2 : ℕ) + (m+1)/2 = m := by omega
    have hcast : (↑(m/2 : ℕ) : ℝ) + ↑((m+1)/2 : ℕ) = m := by exact_mod_cast h
    rw [splitNumerator_step, ih, show (m+2)/2=m/2+1 by omega,
      show (m+2+1)/2=(m+1)/2+1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linear_combination -2 * hcast

theorem yuleRootMean (k : ℕ) (hk : 3≤k) : rootMean .yule k = ((k/2 : ℕ) : ℝ)/(2*(k/2)-1 : ℕ) := by
  have he : rootMean .yule k =
      splitNumerator (k-1) / ((↑(k-1 : ℕ) : ℝ) * ↑(k-2 : ℕ)) := by
    unfold rootMean splitNumerator
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_div]
    apply Finset.sum_congr (by simp)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [Nat.add_comm 1 i]
    rw [prob, toll, show i+1+(k-(i+1))=k by omega]
    rw [Nat.cast_sub (by omega : i+1 ≤ k), Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have harg : (i : ℝ) + 1 - ((k : ℝ) - ((i : ℝ) + 1)) = 2 * (i : ℝ) + 1 - ((k : ℝ) - 1) := by ring
    rw [harg, div_mul_eq_div_div]
    ring
  rw [he, splitNumerator_even_odd, show k-1+1=k by omega]
  have hodd : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hodd with h | h
  · have he1 : k-1=2*(k/2)-1 := by omega
    have he2 : k-2=2*((k-1)/2) := by omega
    have hn1 : ((↑(k-1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : ((↑((k-1)/2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← he1, he2, Nat.cast_mul]
    push_cast
    field_simp
  · have he1 : k-1=2*(k/2) := by omega
    have he2 : k-2=2*(k/2)-1 := by omega
    have he3 : (k-1)/2=k/2 := by omega
    have hn1 : ((↑(k/2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : ((↑(k-2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [he3, ← he2, he1, Nat.cast_mul]
    push_cast
    field_simp

theorem yuleMeanFour : mean .yule 4 = 2/3 := by
  rw [finiteMean .yule 4 (by decide), cladeSum,
    show Finset.Icc 2 4 = {2,3,4} by decide]
  have h2 : rootMean .yule 2 = 0 := by norm_num [rootMean, prob, toll, show Finset.Ico 1 2 = {1} by decide]
  have h3 := yuleRootMean 3 (by decide)
  have h4 := yuleRootMean 4 (by decide)
  norm_num [clades, h2, h3, h4]

theorem yuleCenterBelowHalf : alpha .yule < 1/2 := by
  unfold alpha
  linarith [Real.log_two_lt_d9]

/-- A fixed gap between the mean and the threshold bounds the classification error by
the variance divided by the square of the gap. -/
theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : thresholdGap M n gap) :
    error M n ≤ variance M n / gap^2 := by
  classical
  unfold error variance
  rw [div_eq_inv_mul (average M n _) (gap^2), ← average_mul]
  simp only [average_as_mass]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by unfold mass; positivity)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hg)).2
  cases M with
  | yule =>
    change mean .yule n + gap ≤ 1/2 at hgap
    by_cases ht : t.index ≤ (2 : ℝ)⁻¹
    · simpa [ht] using sq_nonneg (t.index - mean .yule n)
    · have h : gap ≤ t.index - mean Model.yule n := by linarith
      have hs : gap^2 ≤ (t.index - mean Model.yule n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ t.index - mean Model.yule n + gap by linarith)]
      simpa [ht] using hs
  | uniform =>
    change 1/2 + gap ≤ mean .uniform n at hgap
    by_cases ht : t.index ≤ (2 : ℝ)⁻¹
    · have h : gap ≤ mean Model.uniform n - t.index := by linarith
      have hs : gap^2 ≤ (t.index - mean Model.uniform n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ mean Model.uniform n - t.index + gap by linarith)]
      simpa [not_lt_of_ge ht] using hs
    · simpa [lt_of_not_ge ht] using sq_nonneg (t.index - mean .uniform n)

theorem thresholdError_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  have hcenter : match M with | .yule => alpha M < 1/2 | .uniform => 1/2 < alpha M := by
    cases M with
    | yule => exact yuleCenterBelowHalf
    | uniform => linarith [uniformCenterLower]
  obtain ⟨gap, hg, he⟩ : ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ n in atTop,
      match M with
      | .yule => mean M n + gap ≤ 1/2
      | .uniform => 1/2 + gap ≤ mean M n := by
    cases M with
    | yule =>
      refine ⟨(1/2-alpha .yule)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).2 ((1/2+alpha .yule)/2) (by linarith)] with n hn
      linarith
    | uniform =>
      refine ⟨(alpha .uniform-1/2)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).1 ((1/2+alpha .uniform)/2) (by linarith)] with n hn
      linarith
  let B := max 1 (v+1)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B/gap^2, by positivity, ?_⟩
  filter_upwards [he, (tendsto_order.mp hv).2 B (by dsimp [B]; linarith [le_max_right (1 : ℝ) (v+1)]),
    eventually_ge_atTop (1 : ℕ)] with n hn hvar hp
  have hp' : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp
  calc
    error M n ≤ variance M n / gap^2 := error_le_variance M n gap hg hn
    _ ≤ (B / n) / gap^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (le_div_iff₀ hp').mpr (by simpa [mul_comm] using hvar.le)
    _ = B / gap^2 / n := by ring

theorem limitingVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    limitVarianceFloor M ≤ v := by
  let c := limitVarianceFloor M
  change c ≤ v
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hf : c * n ≤ (↑(n-2 : ℕ) : ℝ)^2 * variance M n := by
    cases M with
    | yule => exact (fourLeafBound n hn).1
    | uniform => exact (fourLeafBound n hn).2
  have hvar : 0 ≤ variance M n := by
    unfold variance
    rw [average_as_mass]
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (by unfold mass; positivity) (sq_nonneg _)
  have hs : (↑(n-2 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2 := by
    have hc : (↑(n-2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    gcongr
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_of_mul_le_mul_right ?_ hn'
  calc
    c * n ≤ (↑(n-2 : ℕ) : ℝ)^2 * variance M n := hf
    _ ≤ (n : ℝ)^2 * variance M n := mul_le_mul_of_nonneg_right hs hvar
    _ = (n : ℝ) * variance M n * n := by ring

theorem differentCenters : alpha .yule < 1/2 ∧ (97/192 : ℝ) ≤ alpha .uniform :=
  ⟨yuleCenterBelowHalf, uniformCenterLower⟩

end I2Moments
