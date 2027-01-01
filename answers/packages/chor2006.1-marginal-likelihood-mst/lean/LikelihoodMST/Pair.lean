module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

private theorem cutoff_bounds {r : ℕ} (hr : 2 ≤ r) : 1 / 2 ≤ cutoff r ∧ cutoff r < 1 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold cutoff
  constructor
  · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr']
  · exact sub_lt_self _ (by positivity)

private theorem cutoff_pos {r : ℕ} (hr : 2 ≤ r) : 0 < cutoff r :=
  lt_of_lt_of_le (by norm_num) (cutoff_bounds hr).1

private theorem other_states_pos {r : ℕ} (hr : 2 ≤ r) : 0 < ((r - 1 : ℕ) : ℝ) := by
  exact_mod_cast (show 0 < r - 1 by omega)

private theorem fit_pos {r k d : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hd : 0 < d) :
    0 < fit r k d :=
  lt_min (by positivity) (cutoff_pos hr)

/-- The logarithm tangent for the disagreement term is strict away from the fit. -/
private theorem tangent_bound {r k d : ℕ} (hr : 2 ≤ r) (hd : d ≤ k) (hd' : 0 < d)
    {p a : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1) (hne : p ≠ a) :
    (p - a) * ((k : ℝ) * a - d) / (a * (1 - a)) <
      pairCost r k d p - pairCost r k d a := by
  have hp₁ := sub_pos.mpr hp'
  have ha₁ := sub_pos.mpr ha'
  have hr₁ := (other_states_pos hr).ne'
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp₁ ha₁)
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos hp ha) (mt (div_eq_one_iff_eq ha.ne').mp hne)
  rw [Real.log_div hp₁.ne' ha₁.ne'] at h₁
  rw [Real.log_div hp.ne' ha.ne'] at h₂
  calc
    _ = (p - a) * (((k : ℝ) - d) / (1 - a) - d / a) := by
      field_simp
      ring
    _ = -((k : ℝ) - d) * ((1 - p) / (1 - a) - 1) - d * (p / a - 1) := by
      field_simp
      ring
    _ < _ := by
      rw [pairCost, pairCost, Nat.cast_sub hd, Real.log_div hp.ne' hr₁, Real.log_div ha.ne' hr₁]
      have hkd : 0 ≤ (k : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hd)
      linarith only [mul_le_mul_of_nonneg_left h₁ hkd,
        mul_lt_mul_of_pos_left h₂ (show 0 < (d : ℝ) by positivity)]

private theorem strict_minimum {r k d : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ cutoff r) (hdp : d ≠ 0 → 0 < p) (hne : p ≠ fit r k d) :
    weight r k d < pairCost r k d p := by
  have hp' := hu.trans_lt (cutoff_bounds hr).2
  by_cases hd₀ : d = 0
  · subst d
    have hz : fit r k 0 = 0 := by simp [fit, min_eq_left (cutoff_pos hr).le]
    rw [hz] at hne
    have hlog := Real.log_neg (sub_pos.mpr hp') (sub_lt_self _ (hp.lt_of_ne hne.symm))
    simp only [weight, hz, pairCost, Nat.sub_zero, sub_zero, Nat.cast_zero, zero_mul,
      Real.log_one, mul_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Nat.cast_pos.mpr hk)) hlog
  have ha := fit_pos hr hk (Nat.pos_of_ne_zero hd₀)
  have ha' : fit r k d < 1 := (min_le_right _ _).trans_lt (cutoff_bounds hr).2
  have hsign : 0 ≤ (p - fit r k d) * ((k : ℝ) * fit r k d - d) := by
    have hk' : 0 < (k : ℝ) := by positivity
    unfold fit
    rcases le_total ((d : ℝ) / k) (cutoff r) with h | h
    · rw [min_eq_left h, mul_div_cancel₀ _ hk'.ne', sub_self, mul_zero]
    · rw [min_eq_right h]
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu)
      rw [mul_comm]
      exact sub_nonpos.mpr ((le_div_iff₀ hk').mp h)
  exact sub_pos.mp (lt_of_le_of_lt (div_nonneg hsign (mul_pos ha (sub_pos.mpr ha')).le)
    (tangent_bound hr hd (Nat.pos_of_ne_zero hd₀) (hdp hd₀) hp' ha ha' hne))

/-- Optimality of the clipped disagreement fraction. Paper `lem:pair`. -/
theorem clipped_minimum (r k d : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k)
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ cutoff r) (hdp : d ≠ 0 → 0 < p) :
    weight r k d ≤ pairCost r k d p := by
  rcases eq_or_ne p (fit r k d) with rfl | h
  · exact le_rfl
  · exact (strict_minimum hr hk hd hp hu hdp h).le

private theorem cutoff_cost {r k d : ℕ} (hr : 2 ≤ r) (hd : d ≤ k) :
    pairCost r k d (cutoff r) = k * Real.log r := by
  have he : cutoff r / ((r - 1 : ℕ) : ℝ) = (r : ℝ)⁻¹ := by
    rw [div_eq_iff (other_states_pos hr).ne', Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    unfold cutoff
    field_simp
  rw [pairCost, he, show 1 - cutoff r = (r : ℝ)⁻¹ by simp [cutoff],
    Real.log_inv, Nat.cast_sub hd]
  ring

/-- Below the cutoff, changing agreements to disagreements raises the loss at fixed p. -/
private theorem cost_lt_of_count_lt {r k d l : ℕ} (hr : 2 ≤ r) (hl : l ≤ k) (hdl : d < l)
    {p : ℝ} (hp : 0 < p) (hu : p < cutoff r) : pairCost r k d p < pairCost r k l p := by
  have hr' : 0 < (r : ℝ) := by positivity
  have hr₁ := other_states_pos hr
  have hp₁ := sub_pos.mpr (hu.trans (cutoff_bounds hr).2)
  have hs : 1 < ((r - 1 : ℕ) : ℝ) * (1 - p) / p := by
    have h : 1 / (r : ℝ) < 1 - p := by
      unfold cutoff at hu
      linarith
    rw [lt_div_iff₀ hp, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith only [(div_lt_iff₀ hr').mp h]
  apply sub_pos.mp
  calc
    0 < ((l : ℝ) - d) * Real.log (((r - 1 : ℕ) : ℝ) * (1 - p) / p) :=
      mul_pos (sub_pos.mpr (by exact_mod_cast hdl)) (Real.log_pos hs)
    _ = _ := by
      rw [Real.log_div (mul_pos hr₁ hp₁).ne' hp.ne', Real.log_mul hr₁.ne' hp₁.ne',
        pairCost, pairCost, Nat.cast_sub hl, Nat.cast_sub (hdl.le.trans hl),
        Real.log_div hp.ne' hr₁.ne']
      ring

private theorem compare_fits {r k d l : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hl : l ≤ k) (hdl : d < l) :
    (weight r k d < weight r k l ∧ fit r k d < fit r k l) ∨
    (weight r k d = weight r k l ∧ fit r k d = fit r k l) := by
  have hd := hdl.le.trans hl
  have hp := fit_pos hr hk (Nat.zero_lt_of_lt hdl)
  have hu : fit r k l ≤ cutoff r := min_le_right _ _
  rcases lt_or_ge ((l : ℝ) / k) (cutoff r) with h | h
  · have hf : fit r k l = (l : ℝ) / k := min_eq_left h.le
    have hmin := clipped_minimum r k d hr hk hd _ hp.le hu (fun _ => hp)
    left
    constructor
    · exact hmin.trans_lt (cost_lt_of_count_lt hr hl hdl hp (hf.trans_lt h))
    · rw [hf]
      exact (min_le_left _ _).trans_lt
        (div_lt_div_of_pos_right (by exact_mod_cast hdl) (by positivity))
  · have hf : fit r k l = cutoff r := min_eq_right h
    have hw : weight r k l = k * Real.log r := by rw [weight, hf, cutoff_cost hr hl]
    rw [hw, hf]
    rcases lt_or_eq_of_le (show fit r k d ≤ cutoff r from min_le_right _ _) with h' | h'
    · left
      refine ⟨?_, h'⟩
      rw [← cutoff_cost hr hd]
      exact strict_minimum hr hk hd (cutoff_pos hr).le le_rfl (fun _ => cutoff_pos hr) h'.ne'
    · right
      exact ⟨by rw [weight, h', cutoff_cost hr hd], h'⟩

private theorem cast_key {r k d : ℕ} (hr : 2 ≤ r) (hk : 0 < k) :
    (key r k d : ℝ) = (r : ℝ) * k * fit r k d := by
  rw [key, fit, Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
  · unfold cutoff
    field_simp

/-- Exact order by integer keys, including ties. Paper `lem:pair`. -/
theorem key_order (r k d l : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k) (hl : l ≤ k) :
    weight r k d ≤ weight r k l ↔ key r k d ≤ key r k l := by
  rw [← Nat.cast_le (α := ℝ), cast_key hr hk, cast_key hr hk,
    mul_le_mul_iff_right₀ (by positivity)]
  rcases lt_trichotomy d l with h | rfl | h
  · rcases compare_fits hr hk hl h with ⟨hw, hf⟩ | ⟨hw, hf⟩ <;> exact iff_of_true hw.le hf.le
  · simp
  · rcases compare_fits hr hk hd h with ⟨hw, hf⟩ | ⟨hw, hf⟩
    · exact iff_of_false hw.not_ge hf.not_ge
    · exact iff_of_true hw.ge hf.ge

private theorem agreement_bounds {a k : ℝ} (ha : 0 < a) (hk : a < k) :
    0 ≤ (k - a) * -Real.log (1 - a / k) ∧ (k - a) * -Real.log (1 - a / k) ≤ a := by
  have hk' := ha.trans hk
  have h := sub_pos.mpr ((div_lt_one hk').mpr hk)
  have hka := sub_pos.mpr hk
  constructor
  · exact mul_nonneg hka.le (neg_nonneg.mpr
      (Real.log_nonpos h.le (sub_le_self _ (div_pos ha hk').le)))
  · rw [← Real.log_inv]
    calc
      _ ≤ (k - a) * ((1 - a / k)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) hka.le
      _ = a := by
        field_simp
        ring

private theorem weight_expansion {r k a : ℕ} (hr : 2 ≤ r) (ha : 0 < a) (hk : 2 * a ≤ k) :
    weight r k a = ((k : ℝ) - a) * -Real.log (1 - (a : ℝ) / k) + a * Real.log k +
      (a * Real.log ((r - 1 : ℕ) : ℝ) - a * Real.log a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu : (a : ℝ) / k ≤ cutoff r := by
    apply le_trans _ (cutoff_bounds hr).1
    rw [div_le_iff₀ hk']
    linarith only [show (2 : ℝ) * a ≤ k by exact_mod_cast hk]
  rw [weight, fit, min_eq_left hu, pairCost, Nat.cast_sub (by omega : a ≤ k),
    Real.log_div (by positivity) (other_states_pos hr).ne', Real.log_div (by positivity) hk'.ne']
  ring

open Filter Topology

private theorem weight_limit (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    Tendsto (fun k : ℕ => weight r k a / Real.log k) atTop (𝓝 (a : ℝ)) := by
  let s (k : ℕ) := ((k : ℝ) - a) * -Real.log (1 - (a : ℝ) / k)
  let c := a * Real.log ((r - 1 : ℕ) : ℝ) - a * Real.log a
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ k : ℕ in atTop, 0 ≤ s k ∧ s k ≤ a := by
    filter_upwards [eventually_gt_atTop a] with k hk
    exact agreement_bounds (by positivity) (by exact_mod_cast hk)
  have hs : Tendsto (fun k => s k / Real.log k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlog.const_div_atTop a) ?_ ?_
    · filter_upwards [hb] with k hk
      exact div_nonneg hk.1 (Real.log_natCast_nonneg k)
    · filter_upwards [hb] with k hk
      exact div_le_div_of_nonneg_right hk.2 (Real.log_natCast_nonneg k)
  have h := (hs.add (tendsto_const_nhds (x := (a : ℝ)))).add (hlog.const_div_atTop c)
  rw [zero_add, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * a)] with k hk
  have hk' : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  rw [weight_expansion hr ha hk, add_div, add_div, mul_div_cancel_right₀ _ hk'.ne']

/-- Limit of the singleton cost comparison. Paper `eq:limit`. -/
theorem singleton_limit (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Filter.Tendsto (fun k : ℕ =>
      ((m : ℝ)-1) * weight r k 2 / (m * weight r k 1)) Filter.atTop
      (nhds (factor m)) := by
  have h₁ := (weight_limit r 1 hr (by decide)).const_mul (m : ℝ)
  have h₂ := (weight_limit r 2 hr (by decide)).const_mul ((m : ℝ) - 1)
  have h := h₂.div h₁ (by positivity)
  have hf : ((m : ℝ) - 1) * (2 : ℕ) / (m * (1 : ℕ) : ℝ) = factor m := by
    norm_num [factor]
    field_simp
  rw [hf] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hk' : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  rw [Pi.div_apply, ← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ hk'.ne']

end LikelihoodMST
