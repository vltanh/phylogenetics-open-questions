module

public import StairsTwo.Operators
import all StairsTwo.Defs
import all StairsTwo.Branching

public noncomputable section
namespace StairsTwo
open Filter Topology
open scoped BigOperators

theorem first_series (M : Model) (w : Toll) : weightedFirst M w = G M w := by
  unfold G
  exact weighted_operator M _ _ (weightedFirst_zero _ _) (weightedFirst_one _ _)
    (by simp [bilinear]) (by simp [bilinear]) (first_coef_row M w)

theorem second_series (M : Model) (w : Toll) (hw : Symmetric w) :
    weightedSecond M w = H M w := by
  unfold H
  rw [← first_series M w]
  exact weighted_operator M _ _ (weightedSecond_zero _ _) (weightedSecond_one _ _)
    (by simp [bilinear, conv])
    (by simp [bilinear, conv, Finset.sum_range_succ])
    (second_coef_row M w hw)

theorem finiteFirst (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (Tree.raw w) = G M w n / tcoeff M n := by
  have hc := (tcoeff_pos M hn).ne'
  rw [← first_series M w]
  change _ = tcoeff M n * average M n (Tree.raw w) / tcoeff M n
  field_simp

theorem finiteSecond (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (fun t => (t.raw w)^2) = H M w n / tcoeff M n := by
  have hc := (tcoeff_pos M hn).ne'
  rw [← second_series M w symm]
  change _ = tcoeff M n * average M n (fun t => (t.raw w)^2) / tcoeff M n
  field_simp

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = (G M ratio n / tcoeff M n)/(n-1 : ℕ) ∧ variance M n = (H M ratio n / tcoeff M n-(G M ratio n / tcoeff M n)^2)/((n-1 : ℕ) : ℝ)^2 := by
  have hs : Symmetric ratio := by
    intro i j
    simp only [ratio, min_comm j i, max_comm j i]
  have hfirst : additiveMean M ratio n = G M ratio n / tcoeff M n := finiteFirst ratio hs M n hn
  refine ⟨by rw [mean_scale, hfirst], ?_⟩
  rw [variance_scale, variance_raw M ratio n hn, hfirst]
  congr 1
  congr 1
  exact finiteSecond ratio hs M n hn

theorem limitVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    (if M = .yule then (49/1620 : ℝ) else 49/2880) ≤ v := by
  let c := if M = .yule then (49/1620 : ℝ) else 49/2880
  change c ≤ v
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hf : c * n ≤ (↑(n-1 : ℕ) : ℝ)^2 * variance M n := by
    cases M with
    | yule => simpa [c] using (finiteLowerBound n hn).1
    | uniform => simpa [c] using (finiteLowerBound n hn).2
  have hvar : 0 ≤ variance M n := by
    unfold variance
    rw [average_as_mass]
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (by unfold mass; positivity) (sq_nonneg _)
  have hs : (↑(n-1 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2 := by
    have hc : (↑(n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    gcongr
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_of_mul_le_mul_right ?_ hn'
  calc
    c * n ≤ (↑(n-1 : ℕ) : ℝ)^2 * variance M n := hf
    _ ≤ (n : ℝ)^2 * variance M n := mul_le_mul_of_nonneg_right hs hvar
    _ = (n : ℝ) * variance M n * n := by ring

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : if M = .yule then 1/2 + gap ≤ mean M n else mean M n + gap ≤ 1/2) :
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
    have hy : 1/2 + gap ≤ mean .yule n := by simpa using hgap
    by_cases ht : (2 : ℝ)⁻¹ < t.stairs
    · simpa [ht] using sq_nonneg (t.stairs - mean .yule n)
    · have h : gap ≤ mean .yule n - t.stairs := by linarith
      have hs : gap^2 ≤ (t.stairs - mean .yule n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ mean .yule n - t.stairs + gap by linarith)]
      simpa [ht] using hs
  | uniform =>
    have hu : mean .uniform n + gap ≤ 1/2 := by simpa using hgap
    by_cases ht : (2 : ℝ)⁻¹ < t.stairs
    · have h : gap ≤ t.stairs - mean .uniform n := by linarith
      have hs : gap^2 ≤ (t.stairs - mean .uniform n)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ t.stairs - mean .uniform n + gap by linarith)]
      simpa [not_le.mpr ht] using hs
    · simpa [le_of_not_gt ht] using sq_nonneg (t.stairs - mean .uniform n)

theorem risk_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  obtain ⟨gap, hg, he⟩ : ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ n in atTop,
      if M = .yule then 1/2 + gap ≤ mean M n else mean M n + gap ≤ 1/2 := by
    cases M with
    | yule =>
      have h := centerOrder.2
      refine ⟨(alpha .yule-1/2)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).1 ((1/2+alpha .yule)/2) (by linarith)] with n hn
      simp only [ite_true]
      linarith
    | uniform =>
      have h := centerOrder.1
      refine ⟨(1/2-alpha .uniform)/2, by linarith, ?_⟩
      filter_upwards [(tendsto_order.mp hm).2 ((1/2+alpha .uniform)/2) (by linarith)] with n hn
      simp only [Model.noConfusion, reduceCtorEq, ite_false]
      linarith
  let B := max 1 (v+1)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B/gap^2, by positivity, ?_⟩
  filter_upwards [he, (tendsto_order.mp hv).2 B (by dsimp [B]; linarith [le_max_right (1 : ℝ) (v+1)]),
    eventually_ge_atTop (1 : ℕ)] with n hn hvar hp
  have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    error M n ≤ variance M n / gap^2 := error_le_variance M n gap hg hn
    _ ≤ (B / n) / gap^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (le_div_iff₀ hp').mpr (by simpa [mul_comm] using hvar.le)
    _ = B / gap^2 / n := by ring

end StairsTwo
