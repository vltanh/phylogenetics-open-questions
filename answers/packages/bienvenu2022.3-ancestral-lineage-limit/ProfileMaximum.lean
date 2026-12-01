import LineageLimit

namespace AncestralLineages
open Filter

/-- Exact loss incurred by moving the remaining-lineage coordinate away from
the maximum of the limiting ancestry profile. -/
theorem profile_peak_gap (M e : ℝ) (he : 0 < e) :
    Real.sqrt e/2 - transformed M e =
      Real.sqrt e*(M-Real.sqrt e)^2/(2*(M^2+e)) := by
  unfold transformed
  have den : M^2+e ≠ 0 := ne_of_gt (by positivity)
  field_simp
  generalize hr : Real.sqrt e = r
  have h : r^2=e := by rw [←hr,Real.sq_sqrt he.le]
  rw [←h]
  ring

theorem profile_le_peak (M e : ℝ) (he : 0 < e) : transformed M e ≤ Real.sqrt e/2 := by
  have gap := profile_peak_gap M e he
  have nonneg : 0 ≤ Real.sqrt e*(M-Real.sqrt e)^2/(2*(M^2+e)) := by positivity
  linarith

theorem profile_eq_peak_iff (M e : ℝ) (he : 0 < e) :
    transformed M e = Real.sqrt e/2 ↔ M=Real.sqrt e := by
  have gap := profile_peak_gap M e he
  constructor
  · intro eq
    by_contra separate
    have sq : 0 < (M-Real.sqrt e)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr separate)
    have strict : 0 < Real.sqrt e*(M-Real.sqrt e)^2/(2*(M^2+e)) := by positivity
    linarith
  · rintro rfl
    simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_div] at gap
    linarith

/-- A one-sided uniform accuracy guarantee at the proposed and limiting
maximizers suffices to control an approximate maximizing location. -/
theorem approximate_peak_location (F : ℝ → ℝ) {e M b ε η : ℝ} (he : 0<e)
    (hM : 0≤M) (hb : M≤b) (noise : 0≤ε) (tol : 0≤η)
    (atM : F M ≤ transformed M e + ε)
    (atPeak : transformed (Real.sqrt e) e ≤ F (Real.sqrt e)+ε)
    (near : F (Real.sqrt e) ≤ F M+η) :
    Real.sqrt e*(M-Real.sqrt e)^2 ≤ 2*(b^2+e)*(2*ε+η) := by
  rw [(profile_eq_peak_iff _ _ he).2 rfl] at atPeak
  have gapbound : Real.sqrt e/2 - transformed M e ≤ 2*ε+η := by linarith
  rw [profile_peak_gap M e he] at gapbound
  have clear := (div_le_iff₀ (by positivity : 0<2*(M^2+e))).1 gapbound
  apply clear.trans
  rw [mul_comm (2*ε+η)]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_le_sq' (by linarith : -b ≤ M) hb])
    (by positivity)

/-- Compact perturbations with vanishing loss preserve both the location and
height of the peak. The approximating functions may live on a sampled grid
when the comparison value at the limiting peak is supplied by interpolation. -/
theorem approximate_peak_limit (F : ℕ → ℝ → ℝ) (M ε η : ℕ → ℝ) (e b : ℝ) (he : 0 < e)
    (errors : Filter.Tendsto ε Filter.atTop (nhds 0))
    (tolerance : Filter.Tendsto η Filter.atTop (nhds 0))
    (control : ∀ᶠ n in Filter.atTop, 0≤M n ∧ M n≤b ∧ 0≤ε n ∧ 0≤η n ∧
      F n (M n) ≤ transformed (M n) e + ε n ∧
      transformed (Real.sqrt e) e ≤ F n (Real.sqrt e)+ε n ∧
      F n (Real.sqrt e) ≤ F n (M n)+η n) :
    Filter.Tendsto M Filter.atTop (nhds (Real.sqrt e)) ∧
    Filter.Tendsto (fun n => F n (M n)) Filter.atTop (nhds (Real.sqrt e/2)) := by
  have hr := Real.sqrt_pos.mpr he
  have loss : Filter.Tendsto (fun n => 2*(b^2+e)*(2*ε n+η n)/Real.sqrt e) Filter.atTop (nhds 0) := by
    simpa using (((errors.const_mul 2).add tolerance).const_mul (2*(b^2+e))).div_const (Real.sqrt e)
  have squares : Filter.Tendsto (fun n => (M n-Real.sqrt e)^2) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds loss
    · exact Filter.Eventually.of_forall (fun n => sq_nonneg _)
    · filter_upwards [control] with n h
      obtain ⟨pos,upper,noise,tol,atM,atPeak,near⟩ := h
      apply (le_div_iff₀ hr).2
      rw [mul_comm]
      exact approximate_peak_location _ he pos upper noise tol atM atPeak near
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.dist_eq] using squares.sqrt
  · have lo := ((tendsto_const_nhds (x:=Real.sqrt e/2)).sub errors).sub tolerance
    have hi := (tendsto_const_nhds (x:=Real.sqrt e/2)).add errors
    simp only [sub_zero,add_zero] at lo hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [control] with n h
      obtain ⟨_,_,_,_,_,atPeak,near⟩ := h
      rw [(profile_eq_peak_iff _ _ he).2 rfl] at atPeak
      linarith
    · filter_upwards [control] with n h
      exact h.2.2.2.2.1.trans (add_le_add_right (profile_le_peak _ _ he) _)

end AncestralLineages
