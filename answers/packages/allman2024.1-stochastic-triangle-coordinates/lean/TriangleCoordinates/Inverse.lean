module

public import TriangleCoordinates.Domain

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem observe_a (p : Parameters) :
    (observe p).a = p.l₂*(weight₁ p+2*crossWeight p+p.x*weight₂ p) := by
  simp only [observe, weight₁, weight₂, crossWeight]
  ring

theorem observe_b (p : Parameters) :
    (observe p).b = weight₁ p+weight₂ p+(3-p.x)*crossWeight p := by
  simp only [observe, weight₁, weight₂, crossWeight]
  ring

theorem observe_e (p : Parameters) :
    (observe p).e = p.l₃*(p.x*weight₁ p+2*crossWeight p+weight₂ p) := by
  simp only [observe, weight₁, weight₂, crossWeight]
  ring

theorem recover_complement (o : Coordinates) (r : ℝ) (hW : W o r ≠ 0) :
    1-(recover o r).g = delta o*V o r/W o r := by
  simp only [recover]
  field_simp
  rw [W_split]
  ring

theorem recover_weight₁ (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hU : U o r ≠ 0)
    (hP : P o r ≠ 0) (hW : W o r ≠ 0) :
    weight₁ (recover o r) = U o r*H₁ o r/(W o r)^2 := by
  simp only [weight₁, recover]
  field_simp

theorem recover_weight₂ (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hV : V o r ≠ 0)
    (hP : P o r ≠ 0) (hW : W o r ≠ 0) :
    weight₂ (recover o r) = V o r*H₂ o r/(W o r)^2 := by
  unfold weight₂
  rw [recover_complement o r hW]
  simp only [recover]
  field_simp

theorem recover_crossWeight (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hW : W o r ≠ 0) :
    crossWeight (recover o r) = P o r*U o r*V o r/(W o r)^2 := by
  unfold crossWeight
  rw [recover_complement o r hW]
  simp only [recover]
  field_simp

theorem observe_recover_allowed (o : Coordinates) (r : ℝ) (ho : Regular o)
    (hfeas : Allowed o r) : observe (recover o r) = o := by
  have hc := ho.1
  have hd := ho.2.1
  have hD0 := ho.2.2.2
  have hr0 := hfeas.1
  have hP0 := hfeas.2.1
  have hU0 : 0 < U o r := by unfold U; positivity
  have hV0 : 0 < V o r := by unfold V; positivity
  have hW0 : 0 < W o r := by rw [W_split]; positivity
  have hr := ne_of_gt hr0
  have hD := ne_of_gt hD0
  have hU := ne_of_gt hU0
  have hV := ne_of_gt hV0
  have hP := ne_of_gt hP0
  have hW := ne_of_gt hW0
  have hw1 := recover_weight₁ o r hr hD hU hP hW
  have hw2 := recover_weight₂ o r hr hD hV hP hW
  have hwc := recover_crossWeight o r hr hD hW
  apply Coordinates.ext
  · calc
      (observe (recover o r)).a = ((U o r)^2*H₁ o r +
          2*P o r*(U o r)^2*V o r+o.f*r*H₂ o r)/(r*(W o r)^2) := by
        rw [observe_a, hw1, hw2, hwc]
        simp only [recover]
        field_simp
      _ = o.a := by rw [a_identity]; field_simp
  · calc
      (observe (recover o r)).b = (U o r*H₁ o r+V o r*H₂ o r+
          P o r*(3*U o r*V o r-o.f*r))/(W o r)^2 := by
        rw [observe_b, hw1, hw2, hwc]
        simp only [recover]
        field_simp
      _ = o.b := by rw [b_identity]; field_simp
  · calc
      (observe (recover o r)).c = ((U o r)^2+delta o*o.f)/W o r := by
        change (recover o r).l₂*((recover o r).g+
          (1-(recover o r).g)*(recover o r).x) = _
        rw [recover_complement o r hW]
        simp only [recover]
        field_simp
      _ = o.c := by rw [c_identity]; field_simp
  · calc
      (observe (recover o r)).d = (delta o*(V o r)^2+o.f*r^2)/W o r := by
        change (recover o r).l₃*(1-(recover o r).g+
          (recover o r).g*(recover o r).x) = _
        rw [recover_complement o r hW]
        simp only [recover]
        field_simp
      _ = o.d := by rw [d_identity]; field_simp
  · calc
      (observe (recover o r)).e = (o.f*r*H₁ o r+
          2*P o r*U o r*(V o r)^2+(V o r)^2*H₂ o r)/(W o r)^2 := by
        rw [observe_e, hw1, hw2, hwc]
        simp only [recover]
        field_simp
      _ = o.e := by rw [e_identity]; field_simp
  · change o.f*r/(U o r*V o r)*(U o r/r)*V o r = o.f
    field_simp

theorem recover_observe_positive (p : Parameters) (hp : Positive p) :
    recover (observe p) (radius p) = p := by
  have hD0 := (observe_regular p hp).2.2.2
  have hr0 := radius_positive p hp
  rcases hp with ⟨hg0,hg1,hx0,hx1,hl10,hl20,hl30,hh10,hh11,hh20,hh21⟩
  have hD := ne_of_gt hD0
  have hr := ne_of_gt hr0
  have hl1 := ne_of_gt hl10
  have hl2 := ne_of_gt hl20
  have hl3 := ne_of_gt hl30
  have hg := ne_of_gt hg0
  have hz := ne_of_gt (sub_pos.mpr hx1)
  apply Parameters.ext
  · simp only [recover]
    rw [U_observe, W_observe, radius_eq]
    field_simp
  · simp only [recover]
    rw [U_observe, V_observe]
    change p.x*p.l₂*p.l₃*radius p/(p.l₂*radius p*p.l₃) = p.x
    field_simp
  · simp only [recover]
    rw [P_observe]
    field_simp
  · simp only [recover]
    rw [U_observe]
    field_simp
  · exact V_observe p
  · simp only [recover]
    rw [H₁_observe, P_observe, U_observe]
    field_simp
  · simp only [recover]
    rw [H₂_observe, P_observe, V_observe]
    field_simp

theorem radius_recover_allowed (o : Coordinates) (r : ℝ) (ho : Regular o)
    (hr : Allowed o r) : radius (recover o r) = r := by
  unfold radius
  rw [observe_recover_allowed o r ho hr]
  simp only [recover, V]
  ring

theorem observe_recover (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hfeas : Feasible o r) : observe (recover o r) = o := by
  exact observe_recover_allowed o r (regular_of_basic o ho) (allowed_of_feasible o r hfeas)

theorem recover_observe (p : Parameters) (hp : Stochastic p) :
    recover (observe p) (radius p) = p := by
  exact recover_observe_positive p (positive_of_stochastic p hp)

theorem radius_recover (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : radius (recover o r) = r := by
  exact radius_recover_allowed o r (regular_of_basic o ho) (allowed_of_feasible o r hr)

end

end TriangleCoordinates
