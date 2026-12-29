module

public import LogDetBound.ModeDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Real Filter Topology

theorem top_ratio (m : ℕ) {z e : ℝ} (hz : 0 < z) (he : 0 < e) :
    mode e (topAge m z e) 1 * mode e (topAge m z e) e ^ m = z := by
  have hh : 0 < 1 + (m : ℝ) * e := by positivity
  have hk : -1 * topAge m z e + m * (-e * topAge m z e) =
      log ((1+e) * (1+e*e)^m * z) := by
    unfold topAge
    field_simp
  unfold mode
  rw [div_pow, div_mul_div_comm, ← Real.exp_natCast_mul, ← Real.exp_add, hk,
    Real.exp_log (by positivity),one_mul]
  field_simp

theorem balanced_peak (m : ℕ) {z : ℝ} (hz : 0 < z) (q : ℝ) :
    balancedValue m 0 0 (topAge m z 0) q = q + (1-q)*z := by
  simp [balancedValue,betweenModes,mode,topAge,Real.exp_log hz]

theorem top_continuous (m : ℕ) {z : ℝ} (hz : 0 < z) :
    ContinuousAt (topAge m z) 0 := by
  unfold topAge
  fun_prop (disch := simp [hz.ne'])

theorem balanced_continuous (m : ℕ) {z : ℝ} (hz : 0 < z) (q : ℝ) :
    ContinuousAt (fun e => balancedValue m e 0 (topAge m z e) q) 0 := by
  have := top_continuous m hz
  unfold balancedValue betweenModes mode
  fun_prop (disch := simp)

theorem balanced_parameters (m : ℕ) {x y z q : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hx : x < q + (1-q)*z) (hy : y < (1-q) + q*z) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 0 < topAge m z e ∧
      x < balancedValue m e 0 (topAge m z e) q ∧
      y < balancedValue m e 0 (topAge m z e) (1-q) := by
  have ht : 0 < topAge m z 0 := by
    simpa [topAge] using Real.log_neg hz hz'
  have hx' : x < balancedValue m 0 0 (topAge m z 0) q := by
    rw [balanced_peak m hz];exact hx
  have hy' : y < balancedValue m 0 0 (topAge m z 0) (1-q) := by
    rw [balanced_peak m hz,sub_sub_cancel];exact hy
  have h₁ : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < topAge m z e :=
    continuousAt_const.eventually_lt (top_continuous m hz) ht
  have h₂ : ∀ᶠ e in 𝓝 (0 : ℝ), x < balancedValue m e 0 (topAge m z e) q :=
    continuousAt_const.eventually_lt (balanced_continuous m hz q) hx'
  have h₃ : ∀ᶠ e in 𝓝 (0 : ℝ), y < balancedValue m e 0 (topAge m z e) (1-q) :=
    continuousAt_const.eventually_lt (balanced_continuous m hz (1-q)) hy'
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨e,⟨h,h'⟩,hh⟩ := (he.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,h,h',hh⟩

theorem balanced_arm (m : ℕ) {e T x : ℝ} (ht : 0 < T) (q : ℝ)
    (hl : mode e T 1 * mode e T e ^ m < x) (hh : x < balancedValue m e 0 T q) :
    ∃ a ∈ Set.Ioo 0 T, balancedValue m e a T q = x := by
  have hcont : ContinuousOn (fun a => balancedValue m e a T q) (Set.Icc 0 T) := by
    unfold balancedValue betweenModes mode
    fun_prop (disch := positivity)
  have h : balancedValue m e T T q = mode e T 1 * mode e T e ^ m := by
    have hq (r : ℝ) : betweenModes e T T q r = mode e T r := by unfold betweenModes; ring
    rw [balancedValue,hq,hq]
  exact intermediate_value_Ioo' ht.le hcont ⟨by rw [h];exact hl,hh⟩

theorem balanced_witness (m : ℕ) {x y z : ℝ} (h : region .balanced x y z) :
    witness .balanced m x y z := by
  obtain ⟨_,_,_,_,hz,hz',hx,hy,hxy⟩ := h
  have hp := sub_pos.mpr hz'
  obtain ⟨q,hq,hq'⟩ := exists_between (show (x-z)/(1-z) < (1-y)/(1-z)
    from (div_lt_div_iff_of_pos_right hp).mpr (by linarith))
  have h₁ := (div_lt_iff₀ hp).mp hq
  have h₂ := (lt_div_iff₀ hp).mp hq'
  obtain ⟨e,he,he',ht,hu,hv⟩ := balanced_parameters m hz hz'
    (show x < q + (1-q)*z by linarith) (show y < (1-q) + q*z by linarith)
  have heq := top_ratio m hz he
  obtain ⟨a,⟨ha,ha'⟩,ea⟩ := balanced_arm m ht q (heq.trans_lt hx) hu
  obtain ⟨b,⟨hb,hb'⟩,eb⟩ := balanced_arm m ht (1-q) (heq.trans_lt hy) hv
  exact ⟨e,a,b,topAge m z e,q,he,he',ha,hb,ha',hb',
    (div_pos (sub_pos.mpr hx) hp).trans hq,
    hq'.trans ((div_lt_one hp).mpr (by linarith)),ea.symm,eb.symm,heq.symm⟩

end

end LogDetBound
