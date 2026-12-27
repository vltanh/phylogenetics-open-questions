module

public import AggregateSplits.CircleDefs
public import AggregateSplits.PairTail

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem calibrated_bounds (u α : ℝ) (hα : 0 < α ∧ α < 1/2) (q : ℕ) (hq : 0 < q)
    (hc : normalCDF u ^ q = 1 - α) :
    q * (1-normalCDF u) ≤ -Real.log (1-α) ∧
    -Real.log (1-α) * normalCDF u ≤ q * (1-normalCDF u) ∧ 0 ≤ -Real.log (1-α) := by
  have hp : 0 < normalCDF u := by
    apply lt_of_le_of_ne (cdf_range u).1
    intro h
    rw [← h, zero_pow hq.ne'] at hc
    linarith [hα.2]
  rw [← hc]
  exact ⟨(log_bounds _ hp _).1, (log_bounds _ hp _).2,
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (cdf_range u).2)).trans (log_bounds _ hp _).1⟩

theorem binomial_floor (m q : ℕ) (hq : 0 < q) (hm : q ≤ m)
    (p a l : ℝ) (hap : a ≤ p) (ha : 0 ≤ a) (hp : p ≤ 1)
    (hl : 0 ≤ l) (hlp : l*p ≤ q*(1-p)) :
    (1+l)*a^m ≤ a^m + m*((1-a)*a^(m-1)) := by
  have h : l*a ≤ m*(1-a) := by
    refine (mul_le_mul_of_nonneg_left hap hl).trans (hlp.trans ?_)
    exact mul_le_mul (by exact_mod_cast hm) (by linarith) (by linarith) (by positivity)
  rw [add_mul, one_mul, ← mul_assoc]
  refine add_le_add_right ?_ _
  rw [← pow_sub_one_mul ((hq.trans_le hm).ne') a, mul_left_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg ha _)

theorem absence_lower (q s : ℕ) (p a l R d c : ℝ) (hp : p ≤ 1)
    (ha : 0 ≤ a) (hap : a ≤ p) (hR : 1 ≤ R) (hl : q*(1-p) ≤ l)
    (hd : 0 ≤ d) (hs : (s:ℝ) ≤ d*q)
    (hx : q*(1-a) ≤ R*(q*(1-p)+c)) :
    p^q + l - (1+d)*R*(l+c) ≤ a^(q+s) := by
  have hq : p^q - a^q ≤ (R-1)*l + R*c := by
    have he := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hR)
    linarith only [power_diff _ _ ha hap hp q, hx, he]
  have h' : (s:ℝ)*(1-a) ≤ d*(R*(l+c)) := by
    have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1-a by linarith)
    rw [mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (hx.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) hd)
  have hc := power_diff a 1 ha (hap.trans hp) le_rfl s
  rw [one_pow] at hc
  have ho : a^q ≤ 1 := pow_le_one₀ ha (hap.trans hp)
  have ho' : a^s ≤ 1 := pow_le_one₀ ha (hap.trans hp)
  rw [pow_add]
  linarith only [hq, h', hc, mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr ho')]

theorem pair_finite {E : Type*} [Fintype E] (crosses : E → E → Prop)
    (n : ℕ) (hn : 4 ≤ n) (hm : Fintype.card E = diagonalCount n)
    (τ u α : ℝ) (hτ : 0 ≤ τ) (hα : 0 < α ∧ α < 1 / 2)
    (calibrated : normalCDF u ^ excludedCount n = 1-α) :
    prob (gaussianScores E) {z | pairEvent crosses u (fun e => z e + τ)} ≤
      1 - (1-Real.log (1-α)) * (1-α - Real.log (1-α) - inflation n τ (-Real.log (1-α))) := by
  obtain ⟨hq, hs, _⟩ := count_ratio n hn
  obtain ⟨hu,hv,hl⟩ := calibrated_bounds u α hα _ hq calibrated
  have hap := cdf_mono (show u-τ ≤ u by linarith)
  have ha := (cdf_range (u-τ)).1
  have hp := (cdf_range u).2
  have he := (count_formula n hn).2.1
  have hb := binomial_floor (diagonalCount n) _ hq (by omega) _ _ _ hap ha hp hl hv
  have hx := absence_lower _ _ _ _ _ _ _ _ hp ha hap
    (Real.one_le_exp (by positivity)) hu (by positivity) hs (truncated_tail u τ hτ n hn)
  rw [calibrated, ← he] at hx
  refine (at_least_two crosses u τ).trans ?_
  rw [hm]
  unfold inflation
  simp only [sub_eq_add_neg] at hx ⊢
  exact add_le_add_right (neg_le_neg
    ((mul_le_mul_of_nonneg_left hx (by linarith)).trans hb)) _

theorem inflation_limit (τ : ℕ → ℝ) (l : ℝ)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n:ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => inflation n (τ n) l) atTop (𝓝 l) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp (small.const_mul (Real.sqrt 6))
  have h := (((tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).const_add 1).mul he).mul
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add l)
  simpa [inflation, Function.comp_def] using h

theorem pair_power_upper (crosses : ∀ n : ℕ, Fin (diagonalCount n) → Fin (diagonalCount n) → Prop)
    (τ u : ℕ → ℝ) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2) (hτ : ∀ n, 0 ≤ τ n)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    (calibrated : ∀ n, 4 ≤ n → (normalCDF (u n))^(excludedCount n) = 1 - α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (gaussianScores (Fin (diagonalCount n)))
        {z | pairEvent (crosses n) (u n) (fun e => z e + τ n)} ≤
          1 - (1 - Real.log (1 - α)) * (1 - α) + ε := by
  intro ε hε
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := 1-α-Real.log (1-α))).sub
      (inflation_limit τ (-Real.log (1-α)) small)).const_mul (1-Real.log (1-α)))
  rw [sub_neg_eq_add, sub_add_cancel] at h
  filter_upwards [eventually_ge_atTop 4, h.eventually_lt_const (lt_add_of_pos_right _ hε)]
    with n hn he
  exact (pair_finite (crosses n) n hn (Fintype.card_fin _) _ _ _ (hτ n) hα (calibrated n hn)
    ).trans he.le

end AggregateSplits
