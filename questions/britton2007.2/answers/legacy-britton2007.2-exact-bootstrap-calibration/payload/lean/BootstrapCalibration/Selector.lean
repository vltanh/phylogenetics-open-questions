import BootstrapCalibration.Profile

namespace BootstrapCalibration
noncomputable section

theorem log_tangent_strict {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    Real.log u < Real.log v + (u-v)/v := by
  have hratio : u/v ≠ 1 := by
    intro h
    have := (div_eq_one_iff_eq (ne_of_gt hv)).1 h
    exact hne this
  have h := Real.log_lt_sub_one_of_pos (div_pos hu hv) hratio
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h
  have heq : u/v-1 = (u-v)/v := by field_simp; ring
  rw [heq] at h
  linarith

theorem inactive_profile {a b h c k : ℝ} (hD : a*k-b*c ≤ 0) :
    profileLog a b h c k = c*Real.log a := by
  simp [profileLog, profilePoint, hD, logObjective]

theorem active_point {a b h c k : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hD : 0 < a*k-b*c) :
    0 < profilePoint a b h c k ∧
    0 ≤ derivativeNumerator a b c k (profilePoint a b h c k) := by
  have h0 : ¬ a*k-b*c ≤ 0 := not_le_of_gt hD
  have hS : 0 < c+k := by
    by_contra h
    have hc0 : c=0 := by linarith
    have hk0 : k=0 := by linarith
    simp [hc0,hk0] at hD
  simp only [profilePoint, if_neg h0]
  split_ifs with h1
  · constructor
    · exact hh
    · dsimp [derivativeNumerator]; nlinarith
  · constructor
    · exact div_pos hD hS
    · have he : derivativeNumerator a b c k ((a*k-b*c)/(c+k)) = 0 := by
        dsimp [derivativeNumerator]
        field_simp
        ring
      exact le_of_eq he.symm

theorem active_profile {a b h c k : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hD : 0 < a*k-b*c) : c*Real.log a < profileLog a b h c k := by
  let w := profilePoint a b h c k
  have hw := active_point hh hc hk hD
  have hwh := (profile_solver (le_of_lt hh) ha hb hc hk).1.2
  have haw : 0 < a-w := by dsimp [w]; linarith
  have hbw : 0 < b+w := by dsimp [w]; linarith [hw.1]
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k=0 := by linarith
    rw [hkz] at hD
    have : 0 ≤ b*c := mul_nonneg (le_of_lt hb) hc
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (log_tangent ha0 haw) hc
  have hne : b ≠ b+w := by dsimp [w]; linarith [hw.1]
  have h2 := mul_lt_mul_of_pos_left (log_tangent_strict hb hbw hne) hk0
  have hid : c*((a-(a-w))/(a-w)) + k*((b-(b+w))/(b+w)) =
      -w * (k/(b+w)-c/(a-w)) := by ring
  have hscore := score_identity (a:=a) (b:=b) (c:=c) (k:=k) (w:=w)
    (ne_of_gt haw) (ne_of_gt hbw)
  have hposscore : 0 ≤ k/(b+w)-c/(a-w) := by
    rw [hscore]
    exact div_nonneg hw.2 (le_of_lt (mul_pos hbw haw))
  have hnon : -w * (k/(b+w)-c/(a-w)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by dsimp [w]; linarith [hw.1]) hposscore
  dsimp [profileLog, logObjective]
  change c*Real.log a < c*Real.log (a-w)+k*Real.log (b+w)-k*Real.log b
  nlinarith

/-- Once the larger count is active, its profile strictly exceeds every smaller count. -/
theorem active_profile_order {a b h c k l : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hlk : l < k) (hD : 0 < a*k-b*c) :
    profileLog a b h c l < profileLog a b h c k := by
  have hk : 0 ≤ k := by linarith
  by_cases hlD : a*l-b*c ≤ 0
  · rw [inactive_profile hlD]
    exact active_profile hh ha hb hc hk hD
  · let w := profilePoint a b h c l
    have hw := active_point hh hc hl (lt_of_not_ge hlD)
    have hsol := profile_solver (le_of_lt hh) ha hb hc hl
    have hbest := (profile_solver (le_of_lt hh) ha hb hc hk).2 w hsol.1
    have hlog : Real.log b < Real.log (b+w) :=
      Real.log_lt_log hb (by dsimp [w]; linarith [hw.1])
    have hprod : 0 < (k-l)*(Real.log (b+w)-Real.log b) := by positivity
    dsimp [logObjective] at hbest
    unfold profileLog
    dsimp [logObjective]
    change c*Real.log (a-w)+l*Real.log (b+w)-l*Real.log b < _
    nlinarith

end
end BootstrapCalibration
