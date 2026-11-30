import FixedK80.LaplacePower

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000
noncomputable section
open FixedK80 MeasureTheory

namespace FixedHKY

lemma mass_pos {p b : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 ≤ b) :
    0 < mass p b := by
  unfold mass
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_pos.mpr hp1).le hb)

lemma binary_denominators {x z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z < 1) :
    0 < x+(1-x)*z ∧ 0 < (1-x)+x*z ∧ 0 < 1-z := by
  have hq : 0 < 1-x := sub_pos.mpr hx1
  exact ⟨add_pos_of_pos_of_nonneg hx (mul_nonneg hq.le hz),
    add_pos_of_pos_of_nonneg hq (mul_nonneg hx.le hz), sub_pos.mpr hz1⟩

theorem binary_score_factor {x Z z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z < 1) :
    binaryScore x Z z = binaryCoefficient x z*(Z-z) := by
  obtain ⟨h0,h1,h2⟩ := binary_denominators hx hx1 hz hz1
  unfold binaryScore binaryCoefficient
  field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2]
  <;> ring

lemma binary_coefficient_pos {x z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z < 1) : 0 < binaryCoefficient x z := by
  obtain ⟨h0,h1,h2⟩ := binary_denominators hx hx1 hz hz1
  have hq : 0 < 1-x := sub_pos.mpr hx1
  unfold binaryCoefficient
  positivity

theorem binary_score_nonneg {x Z z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z < 1) (hZ : z ≤ Z) : 0 ≤ binaryScore x Z z := by
  rw [binary_score_factor hx hx1 hz hz1]
  exact mul_nonneg (binary_coefficient_pos hx hx1 hz hz1).le (sub_nonneg.mpr hZ)

theorem binary_score_pos {x Z z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z < 1) (hZ : z < Z) : 0 < binaryScore x Z z := by
  rw [binary_score_factor hx hx1 hz hz1]
  exact mul_pos (binary_coefficient_pos hx hx1 hz hz1) (sub_pos.mpr hZ)

lemma conditional_bounds {p a s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha : 1 ≤ a) (hs : 0 < s) :
    0 < conditionalCorrelation p a s ∧ conditionalCorrelation p a s < 1 ∧
      0 < mass p (slow s)-fast a s := by
  have hb : 0 < slow s := Real.exp_pos _
  have hb1 : slow s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : 0 < fast a s := Real.exp_pos _
  have hz := mass_pos hp hp1 hb.le
  have hcb : fast a s ≤ slow s := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ha hs.le
    nlinarith
  have hbz : slow s < mass p (slow s) := by
    have h := mul_pos hp (sub_pos.mpr hb1)
    unfold mass
    nlinarith
  have hcz := lt_of_le_of_lt hcb hbz
  exact ⟨div_pos hc hz, (div_lt_one hz).mpr hcz, sub_pos.mpr hcz⟩

lemma conditional_velocity_neg {p a s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha : 1 ≤ a) : conditionalVelocity p a s < 0 := by
  have hb : 0 < slow s := Real.exp_pos _
  have hc : 0 < fast a s := Real.exp_pos _
  have hz := mass_pos hp hp1 hb.le
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hap : 0 < a*p := mul_pos (lt_of_lt_of_le zero_lt_one ha) hp
  have hrem : 0 ≤ (a-1)*((1-p)*slow s) :=
    mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hq.le hb.le)
  unfold conditionalVelocity
  apply div_neg_of_neg_of_pos
  · apply mul_neg_of_pos_of_neg hc
    unfold mass
    nlinarith
  · exact sq_pos_of_pos hz

lemma rpow_ratio_mono {p a b B : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha : 1 ≤ a) (hb : 0 < b) (hbB : b ≤ B) :
    b^a/mass p b ≤ B^a/mass p B := by
  have hB := lt_of_lt_of_le hb hbB
  have hz := mass_pos hp hp1 hb.le
  have hZ := mass_pos hp hp1 hB.le
  have hpow := Real.rpow_le_rpow hb.le hbB (by linarith : 0 ≤ a)
  have hprev := Real.rpow_le_rpow hb.le hbB (sub_nonneg.mpr ha)
  have hbEq : b^a = b^(a-1)*b := by
    simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add hb (a-1) 1
  have hBEq : B^a = B^(a-1)*B := by
    simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add hB (a-1) 1
  have hbase : b^a*B ≤ B^a*b := by
    calc
      b^a*B = b^(a-1)*(b*B) := by rw [hbEq]; ring
      _ ≤ B^(a-1)*(b*B) :=
        mul_le_mul_of_nonneg_right hprev (mul_nonneg hb.le hB.le)
      _ = B^a*b := by rw [hBEq]; ring
  apply (div_le_div_iff₀ hz hZ).mpr
  have h0 := mul_le_mul_of_nonneg_left hpow hp.le
  have h1 := mul_le_mul_of_nonneg_left hbase (sub_pos.mpr hp1).le
  unfold mass
  nlinarith

lemma fast_eq_rpow (a s : ℝ) : fast a s = (slow s)^a := by
  unfold fast slow
  rw [← Real.exp_mul]
  congr 1
  ring

lemma conditional_observed_ge {p a s B C : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha : 1 ≤ a) (hB : slow s ≤ B) (hC : B^a ≤ C) :
    conditionalCorrelation p a s ≤ C/mass p B := by
  have hb : 0 < slow s := Real.exp_pos _
  have hBp := lt_of_lt_of_le hb hB
  calc
    conditionalCorrelation p a s = (slow s)^a/mass p (slow s) := by
      rw [conditionalCorrelation, fast_eq_rpow]
    _ ≤ B^a/mass p B := rpow_ratio_mono hp hp1 ha hb hB
    _ ≤ C/mass p B := div_le_div_of_nonneg_right hC (mass_pos hp hp1 hBp.le).le

/-- The within-class score is its class-mass derivative plus a binary-channel score. -/
lemma block_score_factor (p x z Z c C dz dc : ℝ) (hz : z ≠ 0) (hZ : Z ≠ 0)
    (hA : x*z+(1-x)*c ≠ 0) (hE : (1-x)*z+x*c ≠ 0) (hF : z-c ≠ 0) :
    blockScore p x z Z c C dz dc =
      p*Z*dz/z + p*Z*((dc*z-c*dz)/z^2)*binaryScore x (C/Z) (c/z) := by
  have h0 : x+(1-x)*(c/z) = (x*z+(1-x)*c)/z := by field_simp <;> ring
  have h1 : (1-x)+x*(c/z) = ((1-x)*z+x*c)/z := by field_simp <;> ring
  have h2 : 1-c/z = (z-c)/z := by field_simp <;> ring
  unfold blockScore binaryScore
  rw [h0,h1,h2]
  field_simp [hz,hZ,hA,hE,hF]
  <;> ring

lemma group_score_factor (p b B : ℝ) :
    p*mass p B*((1-p)*(-b))/mass p b +
      (1-p)*mass (1-p) B*(p*(-b))/mass (1-p) b +
      2*p*(1-p)*(1-B)*(b/(1-b)) =
      (-b)*binaryScore p B b := by
  unfold mass binaryScore
  simp only [sub_sub_cancel]
  ring

lemma direct_score_eq_channels (P : Parameters) {B C D s : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) :
    directScore P B C D s = channelScore P B C D s := by
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  have hq1 : 1-P.p < 1 := by linarith [P.p_pos]
  have hxq : 0 < 1-P.x := sub_pos.mpr P.x_lt_one
  have hyq : 0 < 1-P.y := sub_pos.mpr P.y_lt_one
  have hb : 0 < slow s := Real.exp_pos _
  have hc : 0 < fast P.aR s := Real.exp_pos _
  have hd : 0 < fast P.aY s := Real.exp_pos _
  have hz := mass_pos P.p_pos P.p_lt_one hb.le
  have hZ := mass_pos P.p_pos P.p_lt_one hB
  have hw := mass_pos hq hq1 hb.le
  have hW := mass_pos hq hq1 hB
  have hf := (conditional_bounds P.p_pos P.p_lt_one P.aR_ge_one hs).2.2
  have hg := (conditional_bounds hq hq1 P.aY_ge_one hs).2.2
  have hA : 0 < P.x*mass P.p (slow s)+(1-P.x)*fast P.aR s :=
    add_pos (mul_pos P.x_pos hz) (mul_pos hxq hc)
  have hE : 0 < (1-P.x)*mass P.p (slow s)+P.x*fast P.aR s :=
    add_pos (mul_pos hxq hz) (mul_pos P.x_pos hc)
  have hJ : 0 < P.y*mass (1-P.p) (slow s)+(1-P.y)*fast P.aY s :=
    add_pos (mul_pos P.y_pos hw) (mul_pos hyq hd)
  have hK : 0 < (1-P.y)*mass (1-P.p) (slow s)+P.y*fast P.aY s :=
    add_pos (mul_pos hyq hw) (mul_pos P.y_pos hd)
  have hr : ((-P.aR*fast P.aR s)*mass P.p (slow s) -
      fast P.aR s*((1-P.p)*(-slow s)))/(mass P.p (slow s))^2 =
      conditionalVelocity P.p P.aR s := by unfold conditionalVelocity; ring
  have hy : ((-P.aY*fast P.aY s)*mass (1-P.p) (slow s) -
      fast P.aY s*(P.p*(-slow s)))/(mass (1-P.p) (slow s))^2 =
      conditionalVelocity (1-P.p) P.aY s := by
    unfold conditionalVelocity
    simp only [sub_sub_cancel]
    ring
  unfold directScore channelScore
  rw [block_score_factor _ _ _ _ _ _ _ _ (ne_of_gt hz) (ne_of_gt hZ)
      (ne_of_gt hA) (ne_of_gt hE) (ne_of_gt hf),
    block_score_factor _ _ _ _ _ _ _ _ (ne_of_gt hw) (ne_of_gt hW)
      (ne_of_gt hJ) (ne_of_gt hK) (ne_of_gt hg), hr, hy,
    ← group_score_factor P.p (slow s) B]
  unfold conditionalCorrelation
  ring

/-- Once the between-class correlation is too small, all three channel scores
have the same direction. -/
theorem channel_score_negative (P : Parameters) {B C D s : ℝ}
    (hs : 0 < s) (hB : slow s < B) (hC : B^P.aR ≤ C) (hD : B^P.aY ≤ D) :
    channelScore P B C D s < 0 := by
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  have hq1 : 1-P.p < 1 := by linarith [P.p_pos]
  have hb : 0 < slow s := Real.exp_pos _
  have hb1 : slow s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hBp := lt_trans hb hB
  have hz := mass_pos P.p_pos P.p_lt_one hBp.le
  have hw := mass_pos hq hq1 hBp.le
  obtain ⟨hc,hc1,_⟩ := conditional_bounds P.p_pos P.p_lt_one P.aR_ge_one hs
  obtain ⟨hd,hd1,_⟩ := conditional_bounds hq hq1 P.aY_ge_one hs
  have hmain : (-slow s)*binaryScore P.p B (slow s) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hb)
      (binary_score_pos P.p_pos P.p_lt_one hb.le hb1 hB)
  have hrc := binary_score_nonneg P.x_pos P.x_lt_one hc.le hc1
    (conditional_observed_ge P.p_pos P.p_lt_one P.aR_ge_one hB.le hC)
  have hyc := binary_score_nonneg P.y_pos P.y_lt_one hd.le hd1
    (conditional_observed_ge hq hq1 P.aY_ge_one hB.le hD)
  have hr : P.p*mass P.p B*conditionalVelocity P.p P.aR s*
      binaryScore P.x (C/mass P.p B) (conditionalCorrelation P.p P.aR s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.p_pos.le hz.le)
        (conditional_velocity_neg P.p_pos P.p_lt_one P.aR_ge_one).le) hrc
  have hy : (1-P.p)*mass (1-P.p) B*conditionalVelocity (1-P.p) P.aY s*
      binaryScore P.y (D/mass (1-P.p) B) (conditionalCorrelation (1-P.p) P.aY s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le hw.le)
        (conditional_velocity_neg hq hq1 P.aY_ge_one).le) hyc
  unfold channelScore
  linarith

end FixedHKY
