module

public import FrequencyUniqueness.Conditioning
public import FrequencyUniqueness.Limit

public section
noncomputable section
namespace FrequencyUniqueness
open Filter Topology

theorem conditioned_quadratic (θ : ℝ) (hθ : 0 < θ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Counts (2*(2*k)^2-2) → Matrix ((2*k)^2) (2*k) → ℝ,
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), MatrixLaw (P z)) →
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), eligible ((2*k)^2) (2*k) z →
        ∃ j, (2*k)^2 < j ∧ j ≤ 2*(2*k)^2 ∧ EpochMarginal j (P z)) →
      1/36 - ε ≤ conditionedFailure θ P := by
  have lim := (quadratic_small 2 (by decide)).const_mul (θ+1)
  simp only [mul_zero] at lim
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds hε)] with k hk small
  intro P hp he
  have kn : 2 ≤ (2*k)^2 := by nlinarith
  have kp : 0 < (k:ℝ) := by positivity
  apply le_trans _ (conditioned_bound kn (by omega) hθ P hp he)
  have harm := harmonic_le_one_add_log (2*(2*k)^2-2)
  have bound : (θ+1) * ((harmonic (2*(2*k)^2-2) : ℝ) / k) ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right harm kp.le)
      (by positivity)) small.le
  push_cast
  field_simp at bound ⊢
  nlinarith

theorem balanced_rate {n m : ℕ} (H : Matrix n m) (hn : 0 < n) (hH : Compatible H)
    (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) (ρ : ℝ) (hρ : 0 < ρ)
    (frac : 2*ρ*n ≤ (s : ℝ)) (size : 1 ≤ ρ*n) :
    (probability (badPhase H) : ℝ) ≤ (1/ρ) * Real.exp (-(ρ^2/2)*n) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have nn : 0 < (n:ℝ) := by positivity
  have pref : ((2*n/s : ℕ) : ℝ) ≤ 1/ρ := by
    have q : ((2*n/s : ℕ) : ℝ) * (s : ℝ) ≤ 2*n := by exact_mod_cast Nat.div_mul_le_self (2*n) s
    rw [le_div_iff₀ hρ]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*n by positivity)
    nlinarith [mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg (α := ℝ) (2*n/s))]
  have ex : -((s:ℝ)*(s-1)/(2*(2*(n:ℝ)-1))) ≤ -(ρ^2/2)*n := by
    rw [neg_mul, neg_le_neg_iff,le_div_iff₀ (by linarith : (0:ℝ)<2*(2*n-1))]
    have term : ρ*n ≤ (s:ℝ)-1 := by linarith
    nlinarith [mul_le_mul frac term (by positivity) (by positivity),
      mul_nonneg (sq_nonneg ρ) nn.le]
  exact (filtered_uniqueness_exponential H hn hH s hs hbal).trans
    (mul_le_mul pref (Real.exp_le_exp.mpr ex) (Real.exp_pos _).le (by positivity))

theorem balanced_limit (m s : ℕ → ℕ) (H : ∀ n, Matrix n (m n)) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ᶠ n in atTop, Compatible (H n) ∧ 0 < s n ∧ Balanced (H n) (s n) ∧
      2*ρ*n ≤ (s n : ℝ)) :
    Tendsto (fun n => (probability (badPhase (H n)) : ℝ)) atTop (𝓝 0) := by
  have sizes : Tendsto (fun n : ℕ => ρ*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  have neg : Tendsto (fun n : ℕ => -(ρ^2/2)*n) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (show (0:ℝ) < ρ^2/2 by positivity))
  have lim := (Real.tendsto_exp_atBot.comp neg).const_mul (1/ρ)
  simp only [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · apply Filter.Eventually.of_forall
    intro n
    unfold probability
    positivity
  · filter_upwards [h,eventually_gt_atTop 0,sizes.eventually (eventually_ge_atTop 1)]
      with n hn hp large
    exact balanced_rate _ hp hn.1 _ hn.2.1 hn.2.2.1 ρ hρ hn.2.2.2 large

end FrequencyUniqueness
