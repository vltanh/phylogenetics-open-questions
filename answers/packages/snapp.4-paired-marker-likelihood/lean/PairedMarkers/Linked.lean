module

public import PairedMarkers.HitDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Filter Topology

variable {c a b r : ℝ}

private theorem eff_pos (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    2*c < effectiveRate c a b r := by
  unfold effectiveRate
  have p : 0 ≤ r * ((2*c+a+b)/(6*c+a+b)) := by positivity
  linarith

private theorem half (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    1/2 < 1 - c / effectiveRate c a b r := by
  have e := eff_pos hc ha hb hr
  have ep : 0 < effectiveRate c a b r := by linarith
  have : c / effectiveRate c a b r < 1 / 2 := (div_lt_iff₀ ep).mpr (by linarith)
  linarith

private theorem denom (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    r < attenuation c a b r := by
  unfold attenuation
  linarith [mul_le_mul_of_nonneg_left (half hc ha hb hr).le hr]

theorem linked_identity (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (x y z : ℝ) (eqs : JointMoments c a b r x y z) :
    (x - separateMoment c a b) / 4 = agreementCov c a b r := by
  obtain ⟨hx,hy,hz⟩ := eqs
  let P := separateMoment c a b
  have pc : (2*c+a+b)*P = c*(c/(c+a)+c/(c+b)) := by
    unfold P separateMoment
    field_simp
    ring
  have diff : c - (c+a+b)*P = c*a*b/((c+a)*(c+b)) := by
    unfold P separateMoment
    field_simp
    ring
  have zz : (6*c+a+b)*(z-P) = 4*c*(y-P) := by linarith
  have z' : ((2*c+a+b)/(6*c+a+b))*(y-P) = y-z := by
    field_simp
    linarith
  have yy : effectiveRate c a b r * (y-P) = c*(x-P) := by
    unfold effectiveRate
    linarith [congrArg (r * ·) z']
  have ep := eff_pos hc ha hb hr
  have pe : 0 < effectiveRate c a b r := by linarith
  have y' : c / effectiveRate c a b r * (x-P) = y-P := by
    field_simp
    linarith
  have xx : attenuation c a b r * (x-P) = c - (c+a+b)*P := by
    unfold attenuation
    linarith [congrArg (r * ·) y']
  have dp := lt_of_le_of_lt hr (denom hc ha hb hr)
  unfold agreementCov
  rw [←diff,←xx]
  exact (div_eq_div_iff (by norm_num) (by positivity)).mpr (by unfold P; ring)

theorem linked_positive (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    0 < agreementCov c a b r := by
  have dp := lt_of_le_of_lt hr (denom hc ha hb hr)
  unfold agreementCov
  positivity

theorem linked_decreases (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    {t : ℝ} (ht : r < t) :
    agreementCov c a b t < agreementCov c a b r := by
  have dp := lt_of_le_of_lt hr (denom hc ha hb hr)
  have ep := eff_pos hc ha hb hr
  have pe : 0 < effectiveRate c a b r := by linarith
  have e : effectiveRate c a b r ≤ effectiveRate c a b t := by
    unfold effectiveRate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.le (by positivity))
  have h := half hc ha hb hr
  unfold agreementCov
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  apply (mul_lt_mul_of_pos_left _ (by norm_num : 0 < (4:ℝ)))
  unfold attenuation
  apply add_lt_add_right
  have s : 1 - c / effectiveRate c a b r ≤ 1 - c / effectiveRate c a b t :=
    sub_le_sub_left (div_le_div_of_nonneg_left hc.le pe e) 1
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (by linarith : 2*r < 2*t) (by linarith))
    (mul_le_mul_of_nonneg_left s (by linarith))

theorem linked_limit (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (agreementCov c a b) atTop (𝓝 0) := by
  have d : Tendsto (attenuation c a b) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop (0:ℝ)).mono
      (fun _ h => (denom hc ha hb h).le)) tendsto_id
  exact tendsto_const_nhds.div_atTop (d.const_mul_atTop (by norm_num : 0 < (4:ℝ)))

end PairedMarkers.Proof
