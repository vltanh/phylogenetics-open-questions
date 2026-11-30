module

public import FilteredBinary.SingleDefs
public import FilteredBinary.GenericSymmetry

@[expose] public section

namespace FilteredBinary.Single

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem square_in_unit {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    0 < a^2 ∧ a^2 < 1 := by
  constructor
  · positivity
  · nlinarith

theorem coordinates_interior (p : GenericEdges) (hp : ValidGenericEdges p) :
    Interior (coordinates p) := by
  rcases hp with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1,hu,hu1,hv,hv1⟩
  have ha2 := square_in_unit ha ha1
  have hc2 := square_in_unit hc hc1
  have hd2 := square_in_unit hd hd1
  have he2 := square_in_unit he he1
  have hu2 := square_in_unit hu hu1
  have hv2 := square_in_unit hv hv1
  constructor
  all_goals dsimp [coordinates]
  · exact ha2.1
  · exact ha2.2
  · positivity
  · calc p.d*p.e < p.d*1 := mul_lt_mul_of_pos_left he1 hd
         _ < 1 := by simpa using hd1
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · calc
      p.a*p.u*p.c*(p.c*p.v*p.d) = (p.a*p.u*p.v*p.d)*p.c^2 := by ring
      _ < (p.a*p.u*p.v*p.d)*1 := mul_lt_mul_of_pos_left hc2.2 (by positivity)
      _ = _ := by ring
  · calc
      p.a*p.u*p.c*(p.a*p.u*p.v*p.d) = (p.a^2*(p.c*p.v*p.d))*p.u^2 := by ring
      _ < (p.a^2*(p.c*p.v*p.d))*1 := mul_lt_mul_of_pos_left hu2.2 (by positivity)
      _ = _ := by ring
  · calc
      p.a*p.u*p.v*p.d*(p.c*p.v*p.e) = (p.d*p.e*(p.a*p.u*p.c))*p.v^2 := by ring
      _ < (p.d*p.e*(p.a*p.u*p.c))*1 := mul_lt_mul_of_pos_left hv2.2 (by positivity)
      _ = _ := by ring
  · calc
      p.d*p.e*(p.c*p.v*p.d) = (p.c*p.v*p.e)*p.d^2 := by ring
      _ < (p.c*p.v*p.e)*1 := mul_lt_mul_of_pos_left hd2.2 (by positivity)
      _ = _ := by ring
  · calc
      p.d*p.e*(p.c*p.v*p.e) = (p.c*p.v*p.d)*p.e^2 := by ring
      _ < (p.c*p.v*p.d)*1 := mul_lt_mul_of_pos_left he2.2 (by positivity)
      _ = _ := by ring

theorem coordinates_compatible (p : GenericEdges) : Compatible (coordinates p) := by
  dsimp [Compatible,coordinates]
  ring

theorem coordinates_admissible (p : GenericEdges) (hp : ValidGenericEdges p) :
    Admissible (coordinates p) :=
  ⟨coordinates_interior p hp, coordinates_compatible p⟩

private theorem sqrt_in_unit {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    0 < Real.sqrt a ∧ Real.sqrt a < 1 := by
  refine ⟨Real.sqrt_pos.2 ha, ?_⟩
  have hs := Real.sq_sqrt (le_of_lt ha)
  have hn := Real.sqrt_nonneg a
  nlinarith

theorem realize_valid (q : Coordinates) (hq : Interior q) : ValidGenericEdges (realize q) := by
  have ca := sqrt_in_unit hq.x_pos hq.x_lt_one
  have cc := sqrt_in_unit (div_pos (mul_pos hq.A_pos hq.C_pos) hq.B_pos)
    ((div_lt_one hq.B_pos).2 hq.c_lt)
  have cd := sqrt_in_unit (div_pos (mul_pos hq.y_pos hq.C_pos) hq.F_pos)
    ((div_lt_one hq.F_pos).2 hq.d_lt)
  have ce := sqrt_in_unit (div_pos (mul_pos hq.y_pos hq.F_pos) hq.C_pos)
    ((div_lt_one hq.C_pos).2 hq.e_lt)
  have cu := sqrt_in_unit (div_pos (mul_pos hq.A_pos hq.B_pos) (mul_pos hq.x_pos hq.C_pos))
    ((div_lt_one (mul_pos hq.x_pos hq.C_pos)).2 hq.u_lt)
  have cv := sqrt_in_unit (div_pos (mul_pos hq.B_pos hq.F_pos) (mul_pos hq.y_pos hq.A_pos))
    ((div_lt_one (mul_pos hq.y_pos hq.A_pos)).2 hq.v_lt)
  exact ⟨ca.1,ca.2,ca.1,ca.2,cc.1,cc.2,cd.1,cd.2,ce.1,ce.2,cu.1,cu.2,cv.1,cv.2⟩

theorem realize_left_equal (q : Coordinates) : (realize q).a = (realize q).b := rfl

theorem coordinates_realize (q : Coordinates) (hq : Admissible q) :
    coordinates (realize q) = q := by
  have hx := hq.1.x_pos
  have hy := hq.1.y_pos
  have hA := hq.1.A_pos
  have hB := hq.1.B_pos
  have hE := hq.1.E_pos
  have hC := hq.1.C_pos
  have hF := hq.1.F_pos
  have sx := Real.sq_sqrt (le_of_lt hx)
  have sc := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hA hC) hB))
  have sd := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hy hC) hF))
  have se := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hy hF) hC))
  have su := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hA hB) (mul_pos hx hC)))
  have sv := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hB hF) (mul_pos hy hA)))
  have hcomp : q.B*q.F = q.E*q.C := hq.2
  have hcsq : q.B^2*q.F^2 = q.E^2*q.C^2 := by
    rw [← mul_pow,← mul_pow,hcomp]
  have hny : 0 ≤ Real.sqrt (q.y*q.C/q.F)*Real.sqrt (q.y*q.F/q.C) := by positivity
  have hnA : 0 ≤ Real.sqrt q.x*Real.sqrt (q.A*q.B/(q.x*q.C))*Real.sqrt (q.A*q.C/q.B) := by positivity
  have hnB : 0 ≤ Real.sqrt q.x*Real.sqrt (q.A*q.B/(q.x*q.C))*Real.sqrt (q.B*q.F/(q.y*q.A))*Real.sqrt (q.y*q.C/q.F) := by positivity
  have hnE : 0 ≤ Real.sqrt q.x*Real.sqrt (q.A*q.B/(q.x*q.C))*Real.sqrt (q.B*q.F/(q.y*q.A))*Real.sqrt (q.y*q.F/q.C) := by positivity
  have hnC : 0 ≤ Real.sqrt (q.A*q.C/q.B)*Real.sqrt (q.B*q.F/(q.y*q.A))*Real.sqrt (q.y*q.C/q.F) := by positivity
  have hnF : 0 ≤ Real.sqrt (q.A*q.C/q.B)*Real.sqrt (q.B*q.F/(q.y*q.A))*Real.sqrt (q.y*q.F/q.C) := by positivity
  ext
  · exact sx
  · apply (sq_eq_sq₀ hny hy.le).1
    rw [mul_pow,sd,se]
    field_simp [ne_of_gt hy,ne_of_gt hC,ne_of_gt hF]
    <;> ring
  · apply (sq_eq_sq₀ hnA hA.le).1
    rw [mul_pow,mul_pow,sx,su,sc]
    field_simp [ne_of_gt hx,ne_of_gt hA,ne_of_gt hB,ne_of_gt hC]
    <;> ring
  · apply (sq_eq_sq₀ hnB hB.le).1
    rw [mul_pow,mul_pow,mul_pow,sx,su,sv,sd]
    field_simp [ne_of_gt hx,ne_of_gt hy,ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hF]
    <;> ring
  · apply (sq_eq_sq₀ hnE hE.le).1
    rw [mul_pow,mul_pow,mul_pow,sx,su,sv,se]
    field_simp [ne_of_gt hx,ne_of_gt hy,ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hF]
    <;> nlinarith only [hcsq]
  · apply (sq_eq_sq₀ hnC hC.le).1
    rw [mul_pow,mul_pow,sc,sv,sd]
    field_simp [ne_of_gt hy,ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hF]
    <;> ring
  · apply (sq_eq_sq₀ hnF hF.le).1
    rw [mul_pow,mul_pow,sc,sv,se]
    field_simp [ne_of_gt hy,ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hF]
    <;> ring

theorem realize_coordinates (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) : realize (coordinates p) = p := by
  rcases hp with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1,hu,hu1,hv,hv1⟩
  have haneq := ne_of_gt ha
  have hcneq := ne_of_gt hc
  have hdneq := ne_of_gt hd
  have heneq := ne_of_gt he
  have huneq := ne_of_gt hu
  have hvneq := ne_of_gt hv
  ext
  · exact Real.sqrt_sq ha.le
  · dsimp [realize,coordinates]
    rw [Real.sqrt_sq ha.le,hl]
  · have hr : (p.a*p.u*p.c)*(p.c*p.v*p.d)/(p.a*p.u*p.v*p.d) = p.c^2 := by
      field_simp [haneq,huneq,hvneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq hc.le]
  · have hr : (p.d*p.e)*(p.c*p.v*p.d)/(p.c*p.v*p.e) = p.d^2 := by
      field_simp [hcneq,hvneq,heneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq hd.le]
  · have hr : (p.d*p.e)*(p.c*p.v*p.e)/(p.c*p.v*p.d) = p.e^2 := by
      field_simp [hcneq,hvneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq he.le]
  · have hr : (p.a*p.u*p.c)*(p.a*p.u*p.v*p.d)/(p.a^2*(p.c*p.v*p.d)) = p.u^2 := by
      field_simp [haneq,hcneq,hvneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq hu.le]
  · have hr : (p.a*p.u*p.v*p.d)*(p.c*p.v*p.e)/((p.d*p.e)*(p.a*p.u*p.c)) = p.v^2 := by
      field_simp [haneq,hcneq,huneq,hdneq,heneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq hv.le]

theorem pairMass_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericPairMass p i = weight (coordinates p) i / 32 := by
  fin_cases i <;>
    simp [genericPairMass,weight,leftWeight,rightWeight,leftMiddleWeight,
      crossMinusWeight,crossPlusWeight,rightMinusWeight,rightPlusWeight,
      coordinates,genericMass,transition,Fintype.sum_bool,hl] <;> ring

theorem observation_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericObservation p i = coordinateObservation (coordinates p) i := by
  simp only [genericObservation,coordinateObservation,pairMass_formula p hl]
  rw [← Finset.sum_div]
  exact div_div_div_cancel_right₀ (by norm_num : (32 : ℝ) ≠ 0) _ _

theorem weight_pos (q : Coordinates) (hq : Admissible q) (i : Fin 10) :
    0 < weight q i := by
  have hm := genericPairMass_pos (realize_valid q hq.1) i
  rw [pairMass_formula _ (realize_left_equal q),coordinates_realize q hq] at hm
  linarith

theorem weight_sum_pos (q : Coordinates) (hq : Admissible q) :
    0 < ∑ i : Fin 10, weight q i := by
  apply Finset.sum_pos
  · intro i _
    exact weight_pos q hq i
  · exact Finset.univ_nonempty

theorem base_pos (q : Coordinates) (hq : Interior q) : 0 < base q :=
  mul_pos (sub_pos.2 hq.x_lt_one) (sub_pos.2 hq.y_lt_one)

theorem data_positive (q : Coordinates) (hq : Admissible q) :
    0 < base q ∧ 0 < r q ∧ 0 < s q := by
  have hd := base_pos q hq.1
  have hP : 0 < leftMiddleWeight q := by simpa [weight] using weight_pos q hq 1
  have hQm : 0 < rightMinusWeight q := by simpa [weight] using weight_pos q hq 7
  have hQp : 0 < rightPlusWeight q := by simpa [weight] using weight_pos q hq 8
  exact ⟨hd,div_pos hP hd,div_pos (add_pos hQm hQp) (mul_pos (by norm_num) hd)⟩

end FilteredBinary.Single
