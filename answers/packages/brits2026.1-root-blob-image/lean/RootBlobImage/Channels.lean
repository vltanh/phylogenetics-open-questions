module

public import RootBlobImage.Defs

@[expose] public section
namespace RootBlobImage

theorem p0_pos {a : Channel} (h : Admissible a) : 0 < p0 a := by
  dsimp [p0]
  linarith [h.x_pos,h.y_pos,h.z_pos]

theorem kernel_sum (a : Channel) : p0 a + p1 a + p2 a + p3 a = 1 := by
  dsimp [p0,p1,p2,p3]
  ring

theorem mul_p1 (a b : Channel) :
    p1 (mul a b) = p0 a * p1 b + p1 a * p0 b + p2 a * p3 b + p3 a * p2 b := by
  dsimp [p0,p1,p2,p3,mul]
  ring

theorem mul_p2 (a b : Channel) :
    p2 (mul a b) = p0 a * p2 b + p2 a * p0 b + p1 a * p3 b + p3 a * p1 b := by
  dsimp [p0,p1,p2,p3,mul]
  ring

theorem mul_p3 (a b : Channel) :
    p3 (mul a b) = p0 a * p3 b + p3 a * p0 b + p1 a * p2 b + p2 a * p1 b := by
  dsimp [p0,p1,p2,p3,mul]
  ring

theorem pair_margins {a : Channel} (h : Admissible a) :
    0 < p1 a + p2 a ∧ 0 < p1 a + p3 a ∧ 0 < p2 a + p3 a := by
  dsimp [p1,p2,p3]
  constructor
  · linarith [h.z_lt]
  constructor
  · linarith [h.y_lt]
  · linarith [h.x_lt]

/- Each summand is nonnegative. If the first coordinate of either mutation
row is positive we use the diagonal term; if both vanish we use the other
two coordinates, which must then both be positive. -/
theorem convolution_coordinate_pos
    {a b c d A B C D : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbc : 0 < b+c) (_hbd : 0 < b+d)
    (_hBC : 0 < B+C) (hBD : 0 < B+D) :
    0 < a*B + b*A + c*D + d*C := by
  have h0 := mul_nonneg ha.le hB
  have h1 := mul_nonneg hb hA.le
  have h2 := mul_nonneg hc hD
  have h3 := mul_nonneg hd hC
  by_cases hbpos : 0 < b
  · have hp := mul_pos hbpos hA
    linarith
  · have hbzero : b = 0 := le_antisymm (le_of_not_gt hbpos) hb
    by_cases hBpos : 0 < B
    · have hp := mul_pos ha hBpos
      linarith
    · have hBzero : B = 0 := le_antisymm (le_of_not_gt hBpos) hB
      have hcpos : 0 < c := by linarith
      have hDpos : 0 < D := by linarith
      have hp := mul_pos hcpos hDpos
      linarith

theorem product_lt_one {s t : ℝ} (hs : s < 1) (ht0 : 0 < t) (ht : t < 1) :
    s*t < 1 := by
  calc
    s*t < 1*t := mul_lt_mul_of_pos_right hs ht0
    _ < 1 := by simpa using ht

theorem mul_strict {a b : Channel} (ha : Admissible a) (hb : Admissible b) :
    Strict (mul a b) := by
  obtain ⟨ha12,ha13,ha23⟩ := pair_margins ha
  obtain ⟨hb12,hb13,hb23⟩ := pair_margins hb
  have h1 : 0 < p1 (mul a b) := by
    rw [mul_p1]
    exact convolution_coordinate_pos (p0_pos ha) (p0_pos hb)
      ha.p1_nonneg ha.p2_nonneg ha.p3_nonneg
      hb.p1_nonneg hb.p2_nonneg hb.p3_nonneg ha12 ha13 hb12 hb13
  have h2 : 0 < p2 (mul a b) := by
    rw [mul_p2]
    exact convolution_coordinate_pos (p0_pos ha) (p0_pos hb)
      ha.p2_nonneg ha.p1_nonneg ha.p3_nonneg
      hb.p2_nonneg hb.p1_nonneg hb.p3_nonneg
      (by simpa [add_comm] using ha12) ha23 (by simpa [add_comm] using hb12) hb23
  have h3 : 0 < p3 (mul a b) := by
    rw [mul_p3]
    exact convolution_coordinate_pos (p0_pos ha) (p0_pos hb)
      ha.p3_nonneg ha.p1_nonneg ha.p2_nonneg
      hb.p3_nonneg hb.p1_nonneg hb.p2_nonneg
      (by simpa [add_comm] using ha13) (by simpa [add_comm] using ha23)
      (by simpa [add_comm] using hb13) (by simpa [add_comm] using hb23)
  refine ⟨?_,h1,h2,h3⟩
  exact ⟨mul_pos ha.x_pos hb.x_pos, product_lt_one ha.x_lt hb.x_pos hb.x_lt,
    mul_pos ha.y_pos hb.y_pos, product_lt_one ha.y_lt hb.y_pos hb.y_lt,
    mul_pos ha.z_pos hb.z_pos, product_lt_one ha.z_lt hb.z_pos hb.z_lt,
    h1.le,h2.le,h3.le⟩

theorem mul_admissible {a b : Channel} (ha : Admissible a) (hb : Admissible b) :
    Admissible (mul a b) := (mul_strict ha hb).adm

theorem blend_p1 (w : ℝ) (a b : Channel) :
    p1 (blend w a b) = w * p1 a + (1-w) * p1 b := by
  dsimp [p1,blend]
  ring
theorem blend_p2 (w : ℝ) (a b : Channel) :
    p2 (blend w a b) = w * p2 a + (1-w) * p2 b := by
  dsimp [p2,blend]
  ring
theorem blend_p3 (w : ℝ) (a b : Channel) :
    p3 (blend w a b) = w * p3 a + (1-w) * p3 b := by
  dsimp [p3,blend]
  ring

theorem convex_bounds {w s t : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < w*s + (1-w)*t ∧ w*s + (1-w)*t < 1 := by
  have hv : 0 < 1-w := sub_pos.mpr hw1
  constructor
  · exact add_pos (mul_pos hw0 hs0) (mul_pos hv ht0)
  · have hgap := add_pos (mul_pos hw0 (sub_pos.mpr hs1))
      (mul_pos hv (sub_pos.mpr ht1))
    nlinarith

theorem blend_admissible {w : ℝ} {a b : Channel}
    (hw0 : 0 < w) (hw1 : w < 1) (ha : Admissible a) (hb : Admissible b) :
    Admissible (blend w a b) := by
  have hx := convex_bounds hw0 hw1 ha.x_pos ha.x_lt hb.x_pos hb.x_lt
  have hy := convex_bounds hw0 hw1 ha.y_pos ha.y_lt hb.y_pos hb.y_lt
  have hz := convex_bounds hw0 hw1 ha.z_pos ha.z_lt hb.z_pos hb.z_lt
  have hv : 0 ≤ 1-w := (sub_pos.mpr hw1).le
  refine ⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,?_,?_,?_⟩
  · rw [blend_p1]
    exact add_nonneg (mul_nonneg hw0.le ha.p1_nonneg) (mul_nonneg hv hb.p1_nonneg)
  · rw [blend_p2]
    exact add_nonneg (mul_nonneg hw0.le ha.p2_nonneg) (mul_nonneg hv hb.p2_nonneg)
  · rw [blend_p3]
    exact add_nonneg (mul_nonneg hw0.le ha.p3_nonneg) (mul_nonneg hv hb.p3_nonneg)

theorem blend_strict {w : ℝ} {a b : Channel}
    (hw0 : 0 < w) (hw1 : w < 1) (ha : Strict a) (hb : Strict b) :
    Strict (blend w a b) := by
  have hv : 0 < 1-w := sub_pos.mpr hw1
  refine ⟨blend_admissible hw0 hw1 ha.adm hb.adm,?_,?_,?_⟩
  · rw [blend_p1]
    exact add_pos (mul_pos hw0 ha.p1_pos) (mul_pos hv hb.p1_pos)
  · rw [blend_p2]
    exact add_pos (mul_pos hw0 ha.p2_pos) (mul_pos hv hb.p2_pos)
  · rw [blend_p3]
    exact add_pos (mul_pos hw0 ha.p3_pos) (mul_pos hv hb.p3_pos)

theorem jc_strict {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Strict (jc t) := by
  have h1 : 0 < p1 (jc t) := by dsimp [p1,jc]; linarith
  have h2 : 0 < p2 (jc t) := by dsimp [p2,jc]; linarith
  have h3 : 0 < p3 (jc t) := by dsimp [p3,jc]; linarith
  exact ⟨⟨ht0,ht1,ht0,ht1,ht0,ht1,h1.le,h2.le,h3.le⟩,h1,h2,h3⟩

theorem effective_strict {b : Blob} (h : Valid b) : Strict (effective b) := by
  have hout := mul_admissible h.outL_adm h.outR_adm
  have huu : Strict (pathUU b) :=
    mul_strict hout (mul_admissible h.uL_adm h.uR_adm)
  have huv : Strict (pathUV b) :=
    mul_strict hout (mul_admissible
      (mul_admissible h.uL_adm (mul_admissible h.rootU_adm h.rootV_adm)) h.vR_adm)
  have hvu : Strict (pathVU b) :=
    mul_strict hout (mul_admissible
      (mul_admissible h.vL_adm (mul_admissible h.rootV_adm h.rootU_adm)) h.uR_adm)
  have hvv : Strict (pathVV b) :=
    mul_strict hout (mul_admissible h.vL_adm h.vR_adm)
  exact blend_strict h.left_pos h.left_lt
    (blend_strict h.right_pos h.right_lt huu huv)
    (blend_strict h.right_pos h.right_lt hvu hvv)

end RootBlobImage
