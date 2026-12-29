import NonbinaryME.Quartet

namespace NonbinaryME

open scoped BigOperators

theorem object_gap_identity (w : Leaf → ℝ) (hw : ∀ i, 0 < w i) (s : Split) :
    starGapNumerator (objectVariance w) s =
      objectGap w s / (w 0 * w 1 * w 2 * w 3) ^ 2 := by
  have h0 := ne_of_gt (hw 0)
  have h1 := ne_of_gt (hw 1)
  have h2 := ne_of_gt (hw 2)
  have h3 := ne_of_gt (hw 3)
  fin_cases s <;>
    simp [starGapNumerator, oppositeVar, objectVariance, leftEnd, rightEnd,
      objectGap, productA, productB, productC]
  all_goals
    field_simp [h0, h1, h2, h3] <;> ring

theorem ordered_products (a b c d : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d ∧
    a * c + b * d ≤ a * b + c * d := by
  have h0 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  have h1 := mul_nonneg (sub_nonneg.mpr hbc)
    (sub_nonneg.mpr (le_trans hab (le_trans hbc hcd)))
  constructor <;> nlinarith

/-- Theorem 5(a): the extremes-versus-middle split is the sole possible dangerous split. -/
theorem ordered_star_safe_iff (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    StarSafe (objectVariance ![a, b, c, d]) ↔
      (a * b + c * d) * (a * c + b * d) ≤
        (a * d + b * c) * ((a * b + c * d) + (a * c + b * d)) := by
  let w : Leaf → ℝ := ![a, b, c, d]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> assumption
  have hP : 0 < (w 0 * w 1 * w 2 * w 3) ^ 2 := by
    have hp : 0 < w 0 * w 1 * w 2 * w 3 :=
      mul_pos (mul_pos (mul_pos (hw 0) (hw 1)) (hw 2)) (hw 3)
    exact sq_pos_of_pos hp
  have hnorm (s : Split) : 0 ≤ starGapNumerator (objectVariance w) s ↔
      0 ≤ objectGap w s := by
    rw [object_gap_identity w hw s]
    constructor
    · intro hh
      have hm := (le_div_iff₀ hP).mp hh
      simpa only [zero_mul] using hm
    · intro hh
      exact div_nonneg hh hP.le
  obtain ⟨hCB, hBA⟩ := ordered_products a b c d hab hbc hcd
  have hA : 0 < a * b + c * d := add_pos (mul_pos ha hb) (mul_pos hc hd)
  have hB : 0 < a * c + b * d := add_pos (mul_pos ha hc) (mul_pos hb hd)
  constructor
  · intro hs
    have hh := (hnorm 2).mp (hs 2)
    simpa [objectGap, productA, productB, productC, w, sub_nonneg] using hh
  · intro hs s
    apply (hnorm s).mpr
    have h0 := mul_nonneg hB.le (sub_nonneg.mpr (le_trans hCB hBA))
    have h1 := mul_nonneg hA.le (sub_nonneg.mpr hCB)
    fin_cases s <;> simp [objectGap, productA, productB, productC, w]
    all_goals nlinarith

theorem normalized_safe (A U B : ℝ) (hU : 2 ≤ U) (hUA : U ≤ A)
    (hA : A ≤ 4) (hB : 2 ≤ B) :
    A ^ 2 + U ^ 2 - 4 - A * B * U ≤ 0 := by
  have hp : 0 ≤ (2 - (A - U)) * (2 + (A - U)) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ A * (B - 2) * U :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

theorem normalization_identity (a b c d p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    p ^ 2 * q ^ 2 * (((a + d) / p) ^ 2 + ((b + c) / q) ^ 2 - 4 -
      ((a + d) / p) * ((p ^ 2 + q ^ 2) / (p * q)) * ((b + c) / q)) =
    q ^ 2 * (a + d) ^ 2 + p ^ 2 * (b + c) ^ 2 - 4 * p ^ 2 * q ^ 2 -
      (a + d) * (p ^ 2 + q ^ 2) * (b + c) := by
  field_simp [hp, hq] <;> ring

/-- Theorem 5(b): sharp universal taxon-weight range, in a polynomial form. -/
theorem weight_range_safe (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hbound : (a + d) ^ 2 ≤ 16 * a * d) :
    StarSafe (objectVariance ![a, b, c, d]) := by
  apply (ordered_star_safe_iff a b c d ha hb hc hd hab hbc hcd).mpr
  let p := Real.sqrt (a * d)
  let q := Real.sqrt (b * c)
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos ha hd)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hb hc)
  have hp2 : p ^ 2 = a * d := Real.sq_sqrt (mul_pos ha hd).le
  have hq2 : q ^ 2 = b * c := Real.sq_sqrt (mul_pos hb hc).le
  have hU : 2 ≤ (b + c) / q := by
    apply (le_div_iff₀ hq).mpr
    nlinarith [sq_nonneg (b - c)]
  have hA : (a + d) / p ≤ 4 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hAB : a * b ≤ c * d := by
    exact mul_le_mul (le_trans hab hbc) (le_trans hbc hcd) hb.le hc.le
  have hAC : a * c ≤ b * d := by
    exact mul_le_mul hab hcd hc.le hb.le
  have hprod := mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hAC)
  have he : ((a + d) * q) ^ 2 - ((b + c) * p) ^ 2 =
      (c * d - a * b) * (b * d - a * c) := by
    rw [mul_pow, mul_pow, hp2, hq2]
    ring
  have hcross : (b + c) * p ≤ (a + d) * q := by
    have hpos0 : 0 < (b + c) * p := mul_pos (add_pos hb hc) hp
    have hpos1 : 0 < (a + d) * q := mul_pos (add_pos ha hd) hq
    nlinarith
  have hUA : (b + c) / q ≤ (a + d) / p :=
    (div_le_div_iff₀ hq hp).mpr hcross
  have hB : 2 ≤ (p ^ 2 + q ^ 2) / (p * q) := by
    apply (le_div_iff₀ (mul_pos hp hq)).mpr
    nlinarith [sq_nonneg (p - q)]
  have hn := normalized_safe ((a + d) / p) ((b + c) / q)
    ((p ^ 2 + q ^ 2) / (p * q)) hU hUA hA hB
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg p) (sq_nonneg q)) hn
  rw [normalization_identity a b c d p q (ne_of_gt hp) (ne_of_gt hq), hp2, hq2] at hm
  nlinarith

/-- The range condition is attained sharply by weights (1,r,r,r²). -/
theorem family_range_sharp (r : ℝ) (hr : 1 ≤ r) :
    ((1 + r ^ 2) ^ 2 ≤ 16 * r ^ 2 ↔ r ^ 2 - 4 * r + 1 ≤ 0) ∧
    (0 < r ^ 2 - 4 * r + 1 →
      ¬StarSafe (objectVariance (familyWeights r))) := by
  have hrp : 0 < r := by linarith
  have hd := familyDen_pos r hrp
  have hid : (1 + r ^ 2) ^ 2 - 16 * r ^ 2 =
      (r ^ 2 - 4 * r + 1) * familyDen r := by unfold familyDen; ring
  constructor
  · constructor
    · intro hb
      nlinarith
    · intro hb
      have hm := mul_nonpos_of_nonpos_of_nonneg hb hd.le
      nlinarith
  · intro hb hs
    have hv := objectVariance_pos (familyWeights r) (familyWeights_pos r hrp)
    have hsafe := (star_safe_iff _ hv).mp hs (fun _ => 1) 1 (by norm_num) 2
    have hbad := (family_undercuts_iff r hrp (fun _ => 1) 1 (by norm_num)).mpr hb
    rw [family_is_fit r hrp (fun _ => 1) 1] at hbad
    linarith

end NonbinaryME
