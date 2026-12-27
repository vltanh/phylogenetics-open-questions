module

public import ClusterCuts.NetDefs

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Topology

private lemma degree_mass_pos {n k : ℕ} {p : ℝ} (hk : k ≤ n) (hp : 0 < p) (h1 : p < 1) :
    0 < binMass n p k := by
  have : 0 < n.choose k := Nat.choose_pos hk
  have : 0 < 1 - p := sub_pos.mpr h1
  unfold binMass
  positivity

private lemma degree_tail_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (h1 : p < 1) (t : ℝ) :
    0 ≤ binTail n p t := by
  apply sum_nonneg
  intro i hi
  exact (degree_mass_pos (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)) hp h1).le

private lemma degree_ratio_identity (n i : ℕ) (hi : i < n) (p : ℝ) :
    binMass n p i * (((n : ℝ) - i) * p) =
      binMass n p (i+1) * (((i : ℝ) + 1) * (1-p)) := by
  have h : (n.choose (i+1) : ℝ) * ((i : ℝ) + 1) =
      (n.choose i : ℝ) * ((n : ℝ) - i) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub hi.le] at e
    exact e
  unfold binMass
  rw [show n - i = n - (i+1) + 1 by omega, pow_succ, pow_succ]
  linear_combination -p ^ i * (1 - p) ^ (n - (i + 1)) * p * (1 - p) * h

private lemma degree_geometric {n k : ℕ} {p r : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hr : 0 < r) (hk : k < n) (ratio : (k : ℝ) ≤ r * (((n : ℝ) - k) * p)) :
    (1-r) * (∑ i ∈ range (k+1), binMass n p i) ≤ binMass n p k := by
  have mono (i : ℕ) (hi : i < k) : binMass n p i ≤ r * binMass n p (i+1) := by
    have lt := hi.trans hk
    have c : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have b : (((i : ℝ) + 1) * (1-p)) ≤ r * (((n : ℝ) - i) * p) := by
      refine le_trans ?_ (ratio.trans ?_)
      · exact (mul_le_of_le_one_right (by positivity) (by linarith : 1 - p ≤ 1)).trans c
      · gcongr
    apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr lt)) hp)
    rw [degree_ratio_identity n i lt, mul_assoc r, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left b (degree_mass_pos lt hp h1).le
  suffices h : ∀ j ≤ k, (1-r) * (∑ i ∈ range (j+1), binMass n p i) ≤ binMass n p j from
    h k le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [Finset.sum_range_succ, sum_range_zero, zero_add]
    nlinarith [mul_pos hr (degree_mass_pos (Nat.zero_le n) hp h1)]
  | succ j ih =>
    rw [sum_range_succ, mul_add]
    linarith [ih (by omega), mono j hj]

private lemma degree_bin_tail_le {n k : ℕ} {p r t : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hr : 0 < r) (hr1 : r < 1) (hk : k < n) (bound : t < (k : ℝ) + 1)
    (ratio : (k : ℝ) ≤ r * (((n : ℝ) - k) * p)) :
    binTail n p t ≤ binMass n p k / (1-r) := by
  have tail : binTail n p t ≤ ∑ i ∈ range (k+1), binMass n p i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      have : (i : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt (mem_filter.mp hi).2 bound
      exact mem_range.mpr (by exact_mod_cast this)
    · intro i hi _
      exact (degree_mass_pos ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hk.le) hp h1).le
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]
  exact (mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr hr1.le)).trans
    (degree_geometric hp h1 hr hk ratio)

private lemma degree_bin_mass_le {n k : ℕ} {p t : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hk : k ≤ n) (ht : (k : ℝ) ≤ t) : binMass n p k ≤ binTail n p t := by
  apply single_le_sum
  · intro i hi
    exact (degree_mass_pos (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)) hp h1).le
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), ht⟩

private lemma degree_log_mass {n k : ℕ} {p : ℝ} (hk : k ≤ n) (hp : 0 < p) (h1 : p < 1) :
    log (binMass n p k) = log (n.choose k) + k * log p + ((n : ℝ) - k) * log (1-p) := by
  have : 0 < n.choose k := Nat.choose_pos hk
  have : 0 < 1 - p := sub_pos.mpr h1
  unfold binMass
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub hk]

private lemma degree_factorial_upper {k : ℕ} (hk : 0 < k) :
    log (k.factorial : ℝ) ≤ k * log k - k + log k / 2 + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_sqrt (by positivity), log_exp] at h
  linarith

private lemma degree_choose_upper {n k : ℕ} (hk : 0 < k) (hk' : k < n) :
    log (n.choose k) ≤ k * log n - (k * log k - k + log k / 2 + log (2*π) / 2) := by
  have : 0 < n.choose k := Nat.choose_pos hk'.le
  have : 0 < n := hk.trans hk'
  have : 0 < k.factorial := Nat.factorial_pos k
  have h := log_le_log (by positivity) (Nat.choose_le_pow_div (α := ℝ) k n)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  exact h.trans (sub_le_sub_left (Stirling.le_log_factorial_stirling hk.ne') _)

private lemma degree_choose_lower {n k : ℕ} (hk : 0 < k) (hk' : k < n) :
    k * log ((n : ℝ) - k) - (k * log k - k + log k / 2 + 1) ≤ log (n.choose k) := by
  have : 0 < n.choose k := Nat.choose_pos hk'.le
  have : 0 < k.factorial := Nat.factorial_pos k
  have h : (n-k)^k ≤ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact le_trans (by gcongr; omega) (Nat.pow_sub_le_descFactorial n k)
  have pos : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hk')
  have hcast : ((n : ℝ) - k)^k ≤ (k.factorial : ℝ) * n.choose k := by
    rw [← Nat.cast_sub hk'.le]
    exact_mod_cast h
  have e := log_le_log (by positivity) hcast
  rw [log_pow, log_mul (by positivity) (by positivity)] at e
  linarith only [e, degree_factorial_upper hk]

private lemma degree_log_mass_upper {n k : ℕ} {p R : ℝ}
    (hp : 0 < p) (h1 : p < 1) (hk : 0 < k) (hk' : k < n) (hR : 0 < R) :
    log (binMass n p k) ≤ k * log R - (1 - 1/R) * (n*p) + k*p -
      log k / 2 - log (2*π) / 2 := by
  have : 0 < n := hk.trans hk'
  have h := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)*p / (R*k))
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hp.ne',
    log_mul hR.ne' (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_sub (k:ℝ) (_ / _), show (k:ℝ) * (n*p / (R*k)) = (1/R) * (n*p) by
    field_simp] at h'
  have bound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr h1))
    (sub_nonneg.mpr (Nat.cast_le.mpr hk'.le : (k:ℝ) ≤ n))
  rw [degree_log_mass hk'.le hp h1]
  linarith only [bound, h', degree_choose_upper hk hk']

private lemma degree_log_mass_lower {n k : ℕ} {p R : ℝ}
    (hp : 0 < p) (h1 : p < 1) (hk : 0 < k) (hk' : k < n) (hR : 0 < R)
    (ratio : R * k ≤ ((n : ℝ) - k) * p) :
    k * (1 + log R) - (n*p)/(1-p) - log k / 2 - 1 ≤ log (binMass n p k) := by
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hk')
  have h := log_le_log (by positivity) ratio
  rw [log_mul hR.ne' (by positivity), log_mul hnk.ne' hp.ne'] at h
  have bound : -((n*p)/(1-p)) ≤ ((n : ℝ) - k) * log (1-p) := by
    have hpos := sub_pos.mpr h1
    calc
      _ = n * (1 - (1-p)⁻¹) := by field_simp; ring
      _ ≤ n * log (1-p) := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hpos)
          (Nat.cast_nonneg n)
      _ ≤ _ := by
        have hlog := log_nonpos hpos.le (by linarith : 1-p ≤ 1)
        linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) hlog]
  rw [degree_log_mass hk'.le hp h1]
  linarith only [bound, degree_choose_lower hk hk',
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

private lemma degree_rate_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    degreeRate y x = x - y - y * log (x/y) := by
  unfold degreeRate
  rw [log_div hy.ne' hx.ne', log_div hx.ne' hy.ne']
  ring

private lemma degree_rate_lt {c x y : ℝ} (hc : 0 < c) (hy : c < y) (hxy : y < x) :
    degreeRate c y < degreeRate c x := by
  have hy' := hc.trans hy
  have hx' := hy'.trans hxy
  have h := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx'.ne' hy'.ne'] at h
  have h' : c * (x/y - 1) < x-y := by
    have e : x-y = y * (x/y - 1) := by field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right hy (sub_pos.mpr ((one_lt_div hy').mpr hxy))
  rw [degree_rate_formula hy' hc, degree_rate_formula hx' hc,
    log_div hy'.ne' hc.ne', log_div hx'.ne' hc.ne']
  linarith only [h', mul_le_mul_of_nonneg_left h hc.le]

private lemma degree_rate_lower {c x z : ℝ} (hc : 0 < c) (hx : 0 < x)
    (rate : degreeRate c z = 1) (hxz : max c x < z) :
    ∃ y : ℝ, 0 < y ∧ y ≤ c ∧ y ≤ x ∧ degreeRate y x < 1 := by
  rcases le_or_gt x c with h | h
  · refine ⟨x, hx, h, le_rfl, ?_⟩
    simp [degreeRate, div_self hx.ne']
  · exact ⟨c, hc, le_rfl, h.le, (degree_rate_lt hc h ((le_max_right c x).trans_lt hxz)).trans_eq rate⟩

private lemma degree_log_tendsto :
    Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma degree_p_limits (a : ℝ) :
    Tendsto (fun m : ℕ => a * log m / m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => log m * (a * log m / m)) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun m : ℕ => log m ^ k / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_natCast_atTop_atTop
  constructor
  · simpa [← mul_div_assoc] using (h 1).const_mul a
  · simpa [pow_two, mul_assoc, mul_left_comm, mul_comm, ← mul_div_assoc] using
      (h 2).const_mul a

private lemma degree_estimates {n : ℕ → ℕ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C) (c H : ℝ) :
    ∀ᶠ m : ℕ in atTop, let p := a * log m / m
                   0 < (m : ℝ) ∧ 0 < log m ∧ 0 < p ∧ p < 1 ∧
                   a*d * log m - 1 ≤ n m * p ∧ (n m * p)/(1-p) ≤ a*d * log m + 1 ∧
                   (c * log m + H) * p ≤ 1 := by
  obtain ⟨C, hC⟩ := size
  let p (m : ℕ) : ℝ := a * log m / m
  obtain ⟨p0, q0⟩ := degree_p_limits a
  have hsum : Tendsto (fun m : ℕ => (C+1)*p m + a*d * (log m * p m)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((p0.const_mul (C+1)).add (q0.const_mul (a*d)))
  have hsum' : Tendsto (fun m : ℕ => c * (log m * p m) + H*p m) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((q0.const_mul c).add (p0.const_mul H))
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    degree_log_tendsto.eventually (eventually_gt_atTop 0), p0.eventually (gt_mem_nhds zero_lt_one),
    hsum.eventually (gt_mem_nhds zero_lt_one), hsum'.eventually (gt_mem_nhds zero_lt_one)]
    with m hC hm hL h1 hsum hsum'
  have hp : 0 < p m := div_pos (mul_pos ha hL) hm
  have ident : d * (m:ℝ) * p m = a*d * log m := by
    dsimp [p]
    field_simp
  have hup := mul_le_mul_of_nonneg_right (abs_le.mp hC).2 hp.le
  have hlow := mul_le_mul_of_nonneg_right (abs_le.mp hC).1 hp.le
  change (C+1)*p m + a*d * (log m * p m) < 1 at hsum
  change c * (log m * p m) + H*p m < 1 at hsum'
  change p m < 1 at h1
  refine ⟨hm, hL, hp, h1, ?_, ?_, ?_⟩
  · change a*d * log m - 1 ≤ n m * p m
    linarith only [hlow, ident, hsum, hp, mul_pos (mul_pos ha hd) (mul_pos hL hp)]
  · change (n m * p m)/(1-p m) ≤ a*d * log m + 1
    rw [div_le_iff₀ (sub_pos.mpr h1)]
    linarith only [hup, ident, hsum]
  · change (c * log m + H) * p m ≤ 1
    linarith only [hsum']

private lemma degree_k_lt_n {n k : ℕ} {p : ℝ} (hp : 0 < p)
    (hk : 0 < ((n:ℝ) - k)*p) : k < n :=
  Nat.cast_lt.mp (sub_pos.mp (pos_of_mul_pos_left hk hp.le))

private lemma degree_tail_upper {m p r c x H : ℝ} {n k : ℕ} (hm : 0 < m) (hL : 0 < log m)
    (hp : 0 < p) (h1 : p < 1) (hc : 0 < c) (hcx : c < x)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hk' : (k:ℝ) ≤ c * log m + H)
    (hk'' : c/2 * log m ≤ k)
    (hn : x * log m - 1 ≤ n*p) (hkp : (c * log m + H) * p ≤ 1)
    (gap : H + 2*r ≤ (r*x-c) * log m) {t : ℝ} (ht : t < (k:ℝ) + 1) :
    binTail n p t ≤
      (exp (H * log (x/c) + (1-1/(x/c)) + 1 - log (2*π) / 2 - log (c/2) / 2) / (1-r)) *
        (m ^ (-degreeRate c x) / √(log m)) := by
  have hx := hc.trans hcx
  have hR : 1 < x/c := (one_lt_div hc).mpr hcx
  have hk0 : 0 < (k : ℝ) := by positivity
  have ratio : (k : ℝ) ≤ r * (((n:ℝ) - k)*p) := by
    have nkp : x * log m - 2 ≤ ((n:ℝ) - k)*p := by
      linarith only [hn, hkp, mul_le_mul_of_nonneg_right hk' hp.le]
    linarith only [hk', gap, mul_le_mul_of_nonneg_left nkp hr.le]
  have hkn := degree_k_lt_n hp (pos_of_mul_pos_right (hk0.trans_le ratio) hr.le)
  have hmass := degree_mass_pos hkn.le hp h1
  refine le_trans (degree_bin_tail_le hp h1 hr hr1 hkn ht ratio) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr1.le)
  have hpow : 0 < m ^ (-degreeRate c x) := by positivity
  rw [← log_le_log_iff hmass (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_div hpow.ne' (by positivity), log_rpow hm, log_sqrt hL.le]
  have hlogk := log_le_log (by positivity) hk''
  rw [log_mul (by positivity) hL.ne'] at hlogk
  have hR' := zero_lt_one.trans hR
  have hnp := mul_le_mul_of_nonneg_left hn
    (sub_nonneg.mpr ((div_le_one hR').mpr hR.le))
  have hklog := mul_le_mul_of_nonneg_right hk' (log_nonneg hR.le)
  have expr : degreeRate c x = (1 - 1/(x/c))*x - c * log (x/c) := by
    rw [degree_rate_formula hx hc, sub_mul, one_mul, show 1/(x/c)*x = c by field_simp]
  rw [expr]
  linarith only [degree_log_mass_upper hp h1 hk hkn hR', hklog, hnp, hlogk,
    mul_le_mul_of_nonneg_right hk' hp.le, hkp]

private lemma degree_tail_lower {m p y x H : ℝ} {n k : ℕ} (hm : 0 < m) (hL : 0 < log m)
    (hp : 0 < p) (h1 : p < 1) (hy : 0 < y) (hyx : y ≤ x)
    (hH : 0 ≤ H) (hk : 0 < k) (hk' : (k:ℝ) ≤ y * log m - (H+3))
    (hk'' : y * log m - (H+4) ≤ (k:ℝ)) (hn : x * log m - 1 ≤ n*p)
    (hn' : (n*p)/(1-p) ≤ x * log m + 1) (hkp : (y * log m + H) * p ≤ 1)
    {t : ℝ} (ht : (k:ℝ) ≤ t) :
    exp (-((H+4) * (1 + log (x/y)) + 2 + log y / 2)) *
      (m ^ (-degreeRate y x) / √(log m)) ≤ binTail n p t := by
  have hx := hy.trans_le hyx
  have hR : 1 ≤ x/y := (one_le_div hy).mpr hyx
  have hR' := zero_lt_one.trans_le hR
  have hk0 : 0 < (k : ℝ) := by positivity
  have hkL : (k:ℝ) ≤ y * log m := by linarith only [hk', hH]
  have ratio : x/y * k ≤ ((n:ℝ) - k)*p := by
    have hkH : (k:ℝ) ≤ y * log m + H := by linarith only [hkL, hH]
    have hkR := mul_le_mul_of_nonneg_left hk' hR'.le
    rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hy.ne'] at hkR
    linarith only [hn, hkp, hH, hkR, mul_le_mul_of_nonneg_right hkH hp.le,
      mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ H+3)]
  have hkn := degree_k_lt_n hp ((mul_pos hR' hk0).trans_le ratio)
  have hmass := degree_mass_pos hkn.le hp h1
  refine le_trans ?_ (degree_bin_mass_le hp h1 hkn.le ht)
  have hpow : 0 < m ^ (-degreeRate y x) := by positivity
  rw [← log_le_log_iff (by positivity) hmass, log_mul (by positivity) (by positivity), log_exp,
    log_div hpow.ne' (by positivity), log_rpow hm, log_sqrt hL.le]
  have hklog := log_le_log hk0 hkL
  rw [log_mul hy.ne' hL.ne'] at hklog
  have hkl := mul_le_mul_of_nonneg_right hk'' (add_nonneg zero_le_one (log_nonneg hR))
  have hrate := congrArg (· * log m) (degree_rate_formula hx hy)
  linarith only [degree_log_mass_lower hp h1 hk hkn hR' ratio, hkl, hklog, hn', hrate]

private lemma degree_le {n : ℕ → ℕ} {t : ℕ → ℝ} {a d c : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * log (m : ℝ)| ≤ C)
    (hx : c < a * d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      binTail (n m) (a * log m / m) (t m) ≤
        K * ((m : ℝ) ^ (-degreeRate c (a*d)) / √(log m)) := by
  obtain ⟨H, ht⟩ := thresh
  let x := a*d
  have hx0 : 0 < x := hc.trans hx
  let r := (c+x)/(2*x)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity : 0 < 2*x)).mpr (by linarith)
  have hgap : 0 < r*x-c := by
    unfold r
    field_simp
    linarith
  let B := H * log (x/c) + (1-1/(x/c)) + 1 - log (2*π) / 2 - log (c/2) / 2
  refine ⟨exp B / (1-r), div_pos (exp_pos B) (sub_pos.mpr hr1), ?_⟩
  filter_upwards [degree_estimates ha hd size c H, ht,
    (degree_log_tendsto.const_mul_atTop (half_pos hc)).eventually (eventually_ge_atTop (H+1)),
    (degree_log_tendsto.const_mul_atTop hgap).eventually (eventually_ge_atTop (H+2*r))]
    with m h thresh hL gap
  obtain ⟨hm, hlog, hp, h1, hn, _, hkp⟩ := h
  let k := ⌊t m⌋₊
  have hfloor : t m < (k:ℝ) + 1 := Nat.lt_floor_add_one (t m)
  have hpos := mul_pos (half_pos hc) hlog
  have ht0 : 0 ≤ t m := by linarith only [hL, (abs_le.mp thresh).1, hpos]
  have hk' : (k:ℝ) ≤ c * log m + H :=
    (Nat.floor_le ht0).trans (by linarith only [(abs_le.mp thresh).2])
  have hk'' : c/2 * log m ≤ k := by linarith only [hfloor, (abs_le.mp thresh).1, hL]
  have hk : 0 < k := Nat.cast_pos.mp (hpos.trans_le hk'')
  exact degree_tail_upper hm hlog hp h1 hc hx hr hr1 hk hk' hk'' hn hkp gap hfloor

private lemma degree_ge {n : ℕ → ℕ} {t : ℕ → ℝ} {a d c : ℝ}
    (ha : 0 < a) (hd : 0 < d)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * log (m : ℝ)| ≤ C)
    {y : ℝ} (hy : 0 < y) (hyc : y ≤ c) (hyx : y ≤ a*d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      K * ((m : ℝ) ^ (-degreeRate y (a*d)) / √(log m)) ≤
        binTail (n m) (a * log m / m) (t m) := by
  obtain ⟨C, ht⟩ := thresh
  let x := a*d
  let H := |C|
  have hH : 0 ≤ H := abs_nonneg C
  let B := (H+4) * (1 + log (x/y)) + 2 + log y / 2
  refine ⟨exp (-B), exp_pos _, ?_⟩
  filter_upwards [degree_estimates ha hd size y H, ht,
    (degree_log_tendsto.const_mul_atTop hy).eventually (eventually_ge_atTop (H+4))]
    with m h thresh hL
  obtain ⟨hm, hlog, hp, h1, hn, hn', hkp⟩ := h
  let k := ⌊y * log m - (H+3)⌋₊
  have floor : y * log m - (H+3) < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 0 < k := Nat.cast_pos.mp (by linarith only [floor, hL] : 0 < (k:ℝ))
  have hk' : (k:ℝ) ≤ y * log m - (H+3) := Nat.floor_le (by linarith only [hL])
  have hk'' : y * log m - (H+4) ≤ (k:ℝ) := by linarith only [floor]
  have hkt : (k:ℝ) ≤ t m := by
    have hCH : C ≤ H := le_abs_self C
    linarith only [hk', hCH, (abs_le.mp thresh).1, mul_le_mul_of_nonneg_right hyc hlog.le]
  exact degree_tail_lower hm hlog hp h1 hy hyx hH hk hk' hk'' hn hn' hkp hkt

/-- The binomial lower tail at a logarithmic threshold below the mean,
including the square root prefactor and bounded rounding errors. -/
theorem degree_order (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : c < a * d) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => (m : ℝ) ^ (-degreeRate c (a*d)) / √(Real.log (m : ℝ))) := by
  obtain ⟨K, hK, hK'⟩ := degree_le ha hd hc size thresh regime
  obtain ⟨J, hJ, hJ'⟩ := degree_ge ha hd size thresh hc le_rfl regime.le
  have hp : ∀ᶠ m : ℕ in atTop,
      0 ≤ binTail (n m) (a * log m / m) (t m) ∧
      0 ≤ (m : ℝ) ^ (-degreeRate c (a*d)) / √(log m) := by
    filter_upwards [degree_estimates ha hd size c 0] with m h
    exact ⟨degree_tail_nonneg _ h.2.2.1 h.2.2.2.1 _, by positivity⟩
  constructor
  · refine Asymptotics.isBigO_iff'.mpr ⟨K, hK, ?_⟩
    filter_upwards [hp, hK'] with m h e
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2] using e
  · refine Asymptotics.isBigO_iff'.mpr ⟨J⁻¹, inv_pos.mpr hJ, ?_⟩
    filter_upwards [hp, hJ'] with m h e
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2, le_inv_mul_iff₀ hJ]
      using e

/-- The scaled degree tail vanishes at and above the critical boundary. -/
theorem degree_upper (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : critical ≤ a * d) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop (nhds 0) := by
  let x := a*d
  have hx : c < x := hcrit.trans_le regime
  have hrate : 1 ≤ degreeRate c x := by
    rcases regime.eq_or_lt with eq | lt
    · simpa [x, ← eq] using rate.ge
    · exact (degree_rate_lt hc hcrit lt).le.trans' rate.ge
  obtain ⟨K, hK, hK'⟩ := degree_le ha hd hc size thresh hx
  have limit : Tendsto (fun m : ℕ => K / √(log m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp degree_log_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit ?_ ?_
  · filter_upwards [degree_estimates ha hd size c 0] with m h
    exact mul_nonneg h.1.le (degree_tail_nonneg _ h.2.2.1 h.2.2.2.1 _)
  filter_upwards [hK', tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with m bound hm
  have hpow := rpow_le_rpow_of_exponent_le hm (neg_le_neg hrate)
  rw [rpow_neg_one] at hpow
  have hm0 := zero_lt_one.trans_le hm
  refine le_trans (mul_le_mul_of_nonneg_left bound hm0.le) ?_
  calc
    _ ≤ (m : ℝ) * (K * ((m : ℝ)⁻¹ / √(log m))) := by gcongr
    _ = K / √(log m) := by field_simp

/-- Below the critical boundary the scaled tail diverges, even when the
threshold is above the mean. -/
theorem degree_lower (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : a * d < critical) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop atTop := by
  let x := a*d
  obtain ⟨y, hy, hyc, hyx, hrate⟩ := degree_rate_lower hc (mul_pos ha hd) rate
    (max_lt hcrit regime)
  obtain ⟨K, hK, hK'⟩ := degree_ge ha hd size thresh hy hyc hyx
  let δ := 1-degreeRate y x
  have hδ : 0 < δ := sub_pos.mpr hrate
  have limit : Tendsto (fun m : ℕ => √(log m) / (m:ℝ) ^ δ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Function.comp_def, sqrt_eq_rpow] using
        (isLittleO_log_rpow_rpow_atTop (1/2) hδ).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    · filter_upwards [degree_log_tendsto.eventually (eventually_gt_atTop 0),
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))] with m hl hm
      exact div_pos (sqrt_pos.mpr hl) (rpow_pos_of_pos hm δ)
  refine tendsto_atTop_mono' atTop ?_ (limit.inv_tendsto_nhdsGT_zero.const_mul_atTop hK)
  filter_upwards [hK', tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))]
    with m bound hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hm.le)
  change K * (√(log m) / (m:ℝ)^δ)⁻¹ ≤ _
  rw [inv_div, show δ = 1 + -degreeRate y (a*d) by rfl, rpow_add hm, rpow_one]
  exact le_of_eq (by ring)

/-- The critical coefficient is the unique solution above the threshold.
It exceeds the threshold by more than one. -/
theorem degree_critical (c : ℝ) (hc : 0 < c) :
    ∃ x : ℝ, c < x ∧ degreeRate c x = 1 ∧ 1 + c < x ∧
      ∀ y : ℝ, c < y → degreeRate c y = 1 → y = x := by
  let z := 2 * (1 + c)
  have hz : c < z := by unfold z; linarith
  have hz0 := hc.trans hz
  have h0 : degreeRate c c = 0 := by simp [degreeRate, div_self hc.ne']
  have h1 : 1 ≤ degreeRate c z := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < z / c / 2)
    rw [log_div (by positivity) (by positivity)] at h
    have hlog : log (z / c) ≤ z / c / 2 := by
      linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h' := mul_le_mul_of_nonneg_left hlog hc.le
    rw [← mul_div_assoc, mul_div_cancel₀ _ hc.ne'] at h'
    rw [degree_rate_formula hz0 hc]
    linarith only [h', show z = 2 * (1+c) from rfl]
  have cont : ContinuousOn (degreeRate c) (Set.Icc c z) := by
    intro x hx
    have hx0 := hc.trans_le hx.1
    unfold degreeRate
    fun_prop (disch := positivity)
  obtain ⟨x, hx, hval⟩ := intermediate_value_Icc hz.le cont
    (show 1 ∈ Set.Icc (degreeRate c c) (degreeRate c z) from ⟨by linarith only [h0], h1⟩)
  have hcx : c < x := hx.1.lt_of_ne (by
    intro eq
    rw [← eq, h0] at hval
    exact zero_ne_one hval)
  refine ⟨x, hcx, hval, ?_, ?_⟩
  · have hx0 := hc.trans hcx
    have hlog := log_neg (div_pos hc hx0) ((div_lt_one hx0).mpr hcx)
    unfold degreeRate at hval
    linarith only [hval, mul_neg_of_pos_of_neg hc hlog]
  · intro y hy he
    rcases lt_trichotomy y x with h | h | h
    · linarith only [degree_rate_lt hc hy h, he, hval]
    · exact h
    · linarith only [degree_rate_lt hc hcx h, he, hval]

private lemma window_scale (A B C x : ℝ) (hx : 0 < x) :
    ∀ᶠ m : ℕ in atTop,
      A * (log (log m))^2 + B * log (log m) + C ≤ x * log m := by
  have h (k : ℕ) : Tendsto (fun m : ℕ => log (log m) ^ k / log m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp degree_log_tendsto
  have lim : Tendsto (fun m : ℕ => (A * (log (log m))^2 + B * log (log m) + C) / log m)
      atTop (𝓝 0) := by
    simpa [add_mul, div_eq_mul_inv, mul_assoc] using
      (((h 2).const_mul A).add ((h 1).const_mul B)).add ((h 0).const_mul C)
  filter_upwards [lim.eventually (gt_mem_nhds hx),
    degree_log_tendsto.eventually (eventually_gt_atTop 0)] with m h hm
  exact ((div_lt_iff₀ hm).mp h).le

private lemma window_tangent {k u R : ℝ} (hk : 0 < k) (hu : 0 < u) (hR : 0 < R)
    (err : (u-R*k)^2 ≤ R*u) :
    k * log R + u/R - 1 ≤ k * (1 + log (u/k)) := by
  have ht := one_sub_inv_le_log_of_pos (by positivity : 0 < u/k / R)
  rw [log_div (by positivity) hR.ne'] at ht
  have hmul := mul_le_mul_of_nonneg_left ht hk.le
  have e : u/R - 1 ≤ k * (2 - (u/k / R)⁻¹) := by
    field_simp
    linarith only [err]
  linarith only [e, hmul]

private lemma window_mass_lower {m p c x beta H : ℝ} {n k : ℕ}
    (hm : 0 < m) (hL : 0 < log m) (hp : 0 < p) (h1 : p < 1) (hc : 0 < c) (hcx : c < x)
    (hk : 0 < k) (hk' : (k:ℝ) ≤ 2*c * log m)
    (hk'' : c * log m + beta * log (log m) - (H+1) ≤ (k:ℝ))
    (hn : x * log m - 1 ≤ n*p) (hn' : (n*p)/(1-p) ≤ x * log m + 1)
    (hkp : 2*c * log m * p ≤ 1) (hu : 0 < x * log m - 2)
    (err : (x * log m - 2 - (x/c)*k)^2 ≤ (x/c)*(x * log m - 2))
    {t : ℝ} (ht : (k:ℝ) ≤ t) :
    exp (-((H+1) * log (x/c) + 2/(x/c) + 3 + log (2*c) / 2)) *
      (m ^ (-degreeRate c x) * log m ^ (beta * log (x/c) - 1/2)) ≤ binTail n p t := by
  have hx := hc.trans hcx
  have hR := div_pos hx hc
  have hk0 : 0 < (k:ℝ) := by positivity
  have hratio : x * log m - 2 ≤ ((n:ℝ) - k) * p := by
    linarith only [hn, hkp, mul_le_mul_of_nonneg_right hk' hp.le]
  have hkn := degree_k_lt_n hp (hu.trans_le hratio)
  have hmass := degree_mass_pos hkn.le hp h1
  have h := degree_log_mass_lower hp h1 hk hkn (div_pos hu hk0)
    (by rwa [div_mul_cancel₀ _ hk0.ne'])
  have htan := window_tangent hk0 hu hR err
  rw [sub_div, show x * log m / (x/c) = c * log m by field_simp] at htan
  have hl := mul_le_mul_of_nonneg_right hk'' (log_nonneg ((one_le_div hc).mpr hcx.le))
  have hklog := log_le_log hk0 hk'
  rw [log_mul (by positivity) hL.ne'] at hklog
  refine le_trans ?_ (degree_bin_mass_le hp h1 hkn.le ht)
  rw [← log_le_log_iff (by positivity) hmass, log_mul (by positivity) (by positivity), log_exp,
    log_mul (x := m ^ (-degreeRate c x)) (by positivity) (by positivity),
    log_rpow hm, log_rpow hL, degree_rate_formula hx hc]
  linarith only [h, htan, hl, hklog, hn']

private lemma window_mass_upper {m p r c x beta H : ℝ} {n k : ℕ}
    (hm : 0 < m) (hL : 0 < log m) (hp : 0 < p) (h1 : p < 1) (hc : 0 < c) (hcx : c < x)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k)
    (hk' : (k:ℝ) ≤ c * log m + (beta * log (log m) + H)) (hk'' : c/2 * log m ≤ k)
    (hn : x * log m - 1 ≤ n*p) (hkp : (c * log m + (beta * log (log m) + H)) * p ≤ 1)
    (gap : beta * log (log m) + H + 2*r ≤ (r*x-c) * log m)
    {t : ℝ} (ht : t < (k:ℝ) + 1) :
    binTail n p t ≤
      (exp (H * log (x/c) + (1-1/(x/c)) + 1 - log (2*π) / 2 - log (c/2) / 2) / (1-r)) *
        (m ^ (-degreeRate c x) * log m ^ (beta * log (x/c) - 1/2)) := by
  refine le_trans (degree_tail_upper hm hL hp h1 hc hcx hr hr1 hk hk' hk'' hn hkp gap ht) ?_
  have e : (beta * log (log m) + H) * log (x/c) + (1-1/(x/c)) + 1 - log (2*π) / 2 -
      log (c/2) / 2 =
      log (log m) * (beta * log (x/c)) +
        (H * log (x/c) + (1-1/(x/c)) + 1 - log (2*π) / 2 - log (c/2) / 2) := by ring
  rw [e, exp_add, ← rpow_def_of_pos hL, sqrt_eq_rpow, rpow_sub hL]
  exact le_of_eq (by ring)

private lemma window_cutoff {t : ℕ → ℝ} {c x r beta H : ℝ}
    (hc : 0 < c) (hcx : c < x) (hgap : 0 < r*x-c)
    (thresh : ∀ᶠ m : ℕ in atTop, |t m - (c * log m + beta * log (log m))| ≤ H) :
    ∀ᶠ m : ℕ in atTop, let k := (⌊t m⌋₊ : ℝ)
      0 ≤ t m ∧ c/2 * log m ≤ k ∧ c * log m + (beta * log (log m) + H) ≤ 2*c * log m ∧
      beta * log (log m) + H + 2*r ≤ (r*x-c) * log m ∧
      0 < x * log m - 2 ∧ (x * log m - 2 - (x/c)*k)^2 ≤ (x/c)*(x * log m - 2) := by
  have hx := hc.trans hcx
  let R := x/c
  have hR : 0 < R := div_pos hx hc
  let B := R * |beta|
  let C := 2 + R * (H+1)
  filter_upwards [thresh, degree_log_tendsto.eventually (eventually_ge_atTop 1),
    (degree_log_tendsto.const_mul_atTop hx).eventually (eventually_gt_atTop 2),
    window_scale 0 |beta| (H+1) (c/2) (half_pos hc),
    window_scale 0 beta (H+2*r) _ hgap,
    window_scale (B^2) (2*B*C) (C^2+2*R) (R*x) (mul_pos hR hx)]
    with m h hL hu hsmall hgap' hs
  let k := (⌊t m⌋₊ : ℝ)
  have ht := abs_le.mp h
  have habs : |beta * log (log m)| ≤ |beta| * log (log m) := by
    rw [abs_mul, abs_of_nonneg (log_nonneg hL)]
  obtain ⟨hl, hh⟩ := abs_le.mp habs
  have h0 : 0 ≤ c * log m := mul_nonneg hc.le (zero_le_one.trans hL)
  have ht0 : 0 ≤ t m := by linarith only [ht.1, hl, hsmall, h0]
  have hfloor : k ≤ t m := Nat.floor_le ht0
  have hfloor' : t m < k + 1 := Nat.lt_floor_add_one _
  refine ⟨ht0, ?_, ?_, ?_, sub_pos.mpr hu, ?_⟩
  · linarith only [ht.1, hl, hsmall, hfloor']
  · linarith only [hh, hsmall, h0]
  · linarith only [hgap']
  have hdiff : |x * log m - 2 - R*k| ≤ B * log (log m) + C := by
    have hb1 : k ≤ c * log m + (|beta| * log (log m) + H + 1) := by
      linarith only [ht.2, hh, hfloor]
    have hb2 : c * log m - (|beta| * log (log m) + H + 1) ≤ k := by
      linarith only [ht.1, hl, hfloor']
    have e : x * log m = R * (c * log m) := by unfold R; field_simp
    rw [e]
    dsimp only [B, C]
    exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hb1 hR.le],
      by linarith only [mul_le_mul_of_nonneg_left hb2 hR.le]⟩
  change (x * log m - 2 - R*k)^2 ≤ R*(x * log m - 2)
  apply (sq_le_sq.mpr (hdiff.trans (le_abs_self _))).trans
  linarith only [hs]

/-- The logarithmic correction to the degree tail has a power determined by
the threshold shift and the ratio of the leading coefficients. -/
theorem degree_window_order (n : ℕ → ℕ) (t : ℕ → ℝ) (c a beta : ℝ) (hc : 0 < c) (hca : c < a)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => (m : ℝ) ^ (-degreeRate c a) *
        Real.log (m : ℝ) ^ (beta * Real.log (a/c) - 1/2)) := by
  obtain ⟨H, ht⟩ := thresh
  have ha := hc.trans hca
  let r := (c+a)/(2*a)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity : 0 < 2*a)).mpr (by linarith)
  have hgap : 0 < r*a-c := by unfold r; field_simp; linarith
  let K := exp (H * log (a/c) + (1-1/(a/c)) + 1 - log (2*π) / 2 - log (c/2) / 2) / (1-r)
  let J := exp (-((H+1) * log (a/c) + 2/(a/c) + 3 + log (2*c) / 2))
  have hK : 0 < K := div_pos (exp_pos _) (sub_pos.mpr hr1)
  have hJ : 0 < J := exp_pos _
  let f (m : ℕ) := binTail (n m) (a * log m / m) (t m)
  let g (m : ℕ) := (m : ℝ) ^ (-degreeRate c a) * log m ^ (beta * log (a/c) - 1/2)
  have bounds : ∀ᶠ m : ℕ in atTop, 0 ≤ f m ∧ 0 ≤ g m ∧ J * g m ≤ f m ∧ f m ≤ K * g m := by
    have est := degree_estimates (n := n) ha zero_lt_one (by simpa using size) (2*c) 0
    simp only [mul_one, add_zero] at est
    filter_upwards [est, window_cutoff hc hca hgap ht, ht] with m e h ht
    obtain ⟨hm, hlog, hp, h1, hn, hn', hkp⟩ := e
    obtain ⟨ht0, hklo, hkhi, gap, hu, err⟩ := h
    let k := ⌊t m⌋₊
    have hk : 0 < k := Nat.cast_pos.mp ((mul_pos (half_pos hc) hlog).trans_le hklo)
    have hk1 : (k:ℝ) ≤ t m := Nat.floor_le ht0
    have hk2 : t m < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    have hk3 : (k:ℝ) ≤ c * log m + (beta * log (log m) + H) := by
      linarith only [hk1, (abs_le.mp ht).2]
    have hk4 : c * log m + beta * log (log m) - (H+1) ≤ (k:ℝ) := by
      linarith only [hk2, (abs_le.mp ht).1]
    refine ⟨degree_tail_nonneg _ hp h1 _, by unfold g; positivity, ?_, ?_⟩
    · exact window_mass_lower hm hlog hp h1 hc hca hk (hk3.trans hkhi) hk4 hn hn' hkp hu err hk1
    · exact window_mass_upper hm hlog hp h1 hc hca hr hr1 hk hk3 hklo hn
        ((mul_le_mul_of_nonneg_right hkhi hp.le).trans hkp) gap hk2
  constructor
  · refine Asymptotics.isBigO_iff'.mpr ⟨K, hK, ?_⟩
    filter_upwards [bounds] with m h
    change ‖f m‖ ≤ K * ‖g m‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2.1] using h.2.2.2
  · refine Asymptotics.isBigO_iff'.mpr ⟨J⁻¹, inv_pos.mpr hJ, ?_⟩
    filter_upwards [bounds] with m h
    change ‖g m‖ ≤ J⁻¹ * ‖f m‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2.1, le_inv_mul_iff₀ hJ]
      using h.2.2.1

end ClusterCuts
