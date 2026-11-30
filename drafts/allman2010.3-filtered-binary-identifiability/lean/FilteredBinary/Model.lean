module

public import FilteredBinary.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace FilteredBinary

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem mass_complement (e : Edges) (i j k l m : Bool) :
    mass e (!i) (!j) (!k) (!l) (!m) = mass e i j k l m := by
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp [mass, transition, Fintype.sum_bool] <;> ring

theorem pairMass_formula (e : Edges) (i : Fin 10) :
    pairMass e i = weight (coordinates e) i / 32 := by
  fin_cases i <;>
    simp [pairMass, weight, leftWeight, rightWeight, leftMiddleWeight,
      rightMiddleWeight, crossWeight, coordinates, mass, transition, Fintype.sum_bool] <;> ring

theorem observation_formula (e : Edges) (i : Fin 10) :
    observation e i = coordinateObservation (coordinates e) i := by
  simp only [observation, coordinateObservation, pairMass_formula]
  rw [← Finset.sum_div]
  exact div_div_div_cancel_right₀ (by norm_num : (32 : ℝ) ≠ 0) _ _

private theorem square_in_unit {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    0 < a ^ 2 ∧ a ^ 2 < 1 := by
  constructor
  · positivity
  · nlinarith

theorem coordinates_admissible (e : Edges) (he : ValidEdges e) : Admissible (coordinates e) := by
  rcases he with ⟨ha, ha1, hc, hc1, hd, hd1, hu, hu1, hv, hv1⟩
  have hapos := square_in_unit ha ha1
  have hdpos := square_in_unit hd hd1
  have hcpos := square_in_unit hc hc1
  have hupos := square_in_unit hu hu1
  have hvpos := square_in_unit hv hv1
  change 0 < e.a ^ 2 ∧ e.a ^ 2 < 1 ∧ 0 < e.d ^ 2 ∧ e.d ^ 2 < 1 ∧ _
  refine ⟨hapos.1, hapos.2, hdpos.1, hdpos.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [coordinates]
  · positivity
  · positivity
  · positivity
  · calc
      e.a * e.u * e.c * (e.c * e.v * e.d) = (e.a * e.u * e.v * e.d) * e.c ^ 2 := by ring
      _ < (e.a * e.u * e.v * e.d) * 1 := mul_lt_mul_of_pos_left hcpos.2 (by positivity)
      _ = _ := by ring
  · calc
      e.a * e.u * e.c * (e.a * e.u * e.v * e.d) =
          (e.a ^ 2 * (e.c * e.v * e.d)) * e.u ^ 2 := by ring
      _ < (e.a ^ 2 * (e.c * e.v * e.d)) * 1 := mul_lt_mul_of_pos_left hupos.2 (by positivity)
      _ = _ := by ring
  · calc
      e.a * e.u * e.v * e.d * (e.c * e.v * e.d) =
          (e.d ^ 2 * (e.a * e.u * e.c)) * e.v ^ 2 := by ring
      _ < (e.d ^ 2 * (e.a * e.u * e.c)) * 1 := mul_lt_mul_of_pos_left hvpos.2 (by positivity)
      _ = _ := by ring

private theorem sqrt_in_unit {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    0 < Real.sqrt a ∧ Real.sqrt a < 1 := by
  refine ⟨Real.sqrt_pos.2 ha, ?_⟩
  have hs := Real.sq_sqrt (le_of_lt ha)
  have hn := Real.sqrt_nonneg a
  nlinarith

theorem realize_valid (q : Coordinates) (hq : Admissible q) : ValidEdges (realize q) := by
  rcases hq with ⟨hx, hx1, hy, hy1, hA, hB, hC, hc, hu, hv⟩
  have ca := sqrt_in_unit hx hx1
  have cd := sqrt_in_unit hy hy1
  have cc := sqrt_in_unit (div_pos (mul_pos hA hC) hB) ((div_lt_one hB).2 hc)
  have cu := sqrt_in_unit (div_pos (mul_pos hA hB) (mul_pos hx hC))
    ((div_lt_one (mul_pos hx hC)).2 hu)
  have cv := sqrt_in_unit (div_pos (mul_pos hB hC) (mul_pos hy hA))
    ((div_lt_one (mul_pos hy hA)).2 hv)
  exact ⟨ca.1, ca.2, cc.1, cc.2, cd.1, cd.2, cu.1, cu.2, cv.1, cv.2⟩

theorem coordinates_realize (q : Coordinates) (hq : Admissible q) :
    coordinates (realize q) = q := by
  rcases hq with ⟨hx, hx1, hy, hy1, hA, hB, hC, hc, hu, hv⟩
  have sx := Real.sq_sqrt (le_of_lt hx)
  have sy := Real.sq_sqrt (le_of_lt hy)
  have sc := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hA hC) hB))
  have su := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hA hB) (mul_pos hx hC)))
  have sv := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hB hC) (mul_pos hy hA)))
  have hnA : 0 ≤ Real.sqrt q.x * Real.sqrt (q.A*q.B/(q.x*q.C)) * Real.sqrt (q.A*q.C/q.B) := by positivity
  have hnB : 0 ≤ Real.sqrt q.x * Real.sqrt (q.A*q.B/(q.x*q.C)) * Real.sqrt (q.B*q.C/(q.y*q.A)) * Real.sqrt q.y := by positivity
  have hnC : 0 ≤ Real.sqrt (q.A*q.C/q.B) * Real.sqrt (q.B*q.C/(q.y*q.A)) * Real.sqrt q.y := by positivity
  ext
  · exact sx
  · exact sy
  · apply (sq_eq_sq₀ hnA (le_of_lt hA)).1
    rw [mul_pow, mul_pow, sx, su, sc]
    field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]
    <;> ring
  · apply (sq_eq_sq₀ hnB (le_of_lt hB)).1
    rw [mul_pow, mul_pow, mul_pow, sx, su, sv, sy]
    field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]
    <;> ring
  · apply (sq_eq_sq₀ hnC (le_of_lt hC)).1
    rw [mul_pow, mul_pow, sc, sv, sy]
    field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]
    <;> ring

theorem realize_coordinates (e : Edges) (he : ValidEdges e) :
    realize (coordinates e) = e := by
  rcases he with ⟨ha,ha1,hc,hc1,hd,hd1,hu,hu1,hv,hv1⟩
  have haneq := ne_of_gt ha
  have hcneq := ne_of_gt hc
  have hdneq := ne_of_gt hd
  have huneq := ne_of_gt hu
  have hvneq := ne_of_gt hv
  ext
  · exact Real.sqrt_sq (le_of_lt ha)
  · have hr : (e.a*e.u*e.c)*(e.c*e.v*e.d)/(e.a*e.u*e.v*e.d) = e.c^2 := by
      field_simp [haneq,huneq,hvneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq (le_of_lt hc)]
  · exact Real.sqrt_sq (le_of_lt hd)
  · have hr : (e.a*e.u*e.c)*(e.a*e.u*e.v*e.d)/(e.a^2*(e.c*e.v*e.d)) = e.u^2 := by
      field_simp [haneq,hcneq,hvneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq (le_of_lt hu)]
  · have hr : (e.a*e.u*e.v*e.d)*(e.c*e.v*e.d)/(e.d^2*(e.a*e.u*e.c)) = e.v^2 := by
      field_simp [haneq,hcneq,huneq,hdneq] <;> ring
    dsimp [realize,coordinates]
    rw [hr,Real.sqrt_sq (le_of_lt hv)]

theorem coordinates_injective {e f : Edges} (he : ValidEdges e) (hf : ValidEdges f)
    (h : coordinates e = coordinates f) : e = f := by
  rw [← realize_coordinates e he, h, realize_coordinates f hf]

theorem transition_pos {z : ℝ} (hz : 0 < z) (hz1 : z < 1) (i j : Bool) :
    0 < transition z i j := by
  unfold transition
  split_ifs <;> linarith

theorem mass_pos (e : Edges) (he : ValidEdges e) (i j k l m : Bool) :
    0 < mass e i j k l m := by
  rcases he with ⟨ha, ha1, hc, hc1, hd, hd1, hu, hu1, hv, hv1⟩
  have hl (h : Bool) : 0 < ∑ g : Bool, transition e.u h g * transition e.a g i * transition e.a g j := by
    apply Finset.sum_pos
    · intro g _
      exact mul_pos (mul_pos (transition_pos hu hu1 h g) (transition_pos ha ha1 g i))
        (transition_pos ha ha1 g j)
    · simp
  have hr (h : Bool) : 0 < ∑ f : Bool, transition e.v h f * transition e.d f l * transition e.d f m := by
    apply Finset.sum_pos
    · intro f _
      exact mul_pos (mul_pos (transition_pos hv hv1 h f) (transition_pos hd hd1 f l))
        (transition_pos hd hd1 f m)
    · simp
  unfold mass
  apply mul_pos (by norm_num)
  apply Finset.sum_pos
  · intro h _
    exact mul_pos (mul_pos (transition_pos hc hc1 h k) (hl h)) (hr h)
  · simp

theorem pairMass_pos (e : Edges) (he : ValidEdges e) (i : Fin 10) : 0 < pairMass e i := by
  fin_cases i <;> dsimp [pairMass] <;> exact mass_pos e he _ _ _ _ _

theorem weight_pos (q : Coordinates) (hq : Admissible q) (i : Fin 10) : 0 < weight q i := by
  have hm := pairMass_pos (realize q) (realize_valid q hq) i
  rw [pairMass_formula, coordinates_realize q hq] at hm
  linarith

theorem weight_sum_pos (q : Coordinates) (hq : Admissible q) : 0 < ∑ i : Fin 10, weight q i := by
  apply Finset.sum_pos
  · intro i _
    exact weight_pos q hq i
  · simp

theorem data_positive (q : Coordinates) (hq : Admissible q) :
    0 < crossWeight q ∧ 0 < r q ∧ 0 < s q := by
  have hd : 0 < crossWeight q := by
    dsimp [crossWeight]
    exact mul_pos (sub_pos.2 hq.2.1) (sub_pos.2 hq.2.2.2.1)
  refine ⟨hd, div_pos ?_ hd, div_pos ?_ hd⟩
  · simpa [weight] using weight_pos q hq 1
  · simpa [weight] using weight_pos q hq 7

end FilteredBinary
