import TriangleCoordinates.Algebra

namespace TriangleCoordinates

theorem observe_basic (p : Parameters) (hp : Stochastic p) : Basic (observe p) := by
  rcases hp with ⟨hg0,hg1,hx0,hx1,hl10,hl11,hl20,hl21,hl30,hl31,hh10,hh11,hh20,hh21⟩
  have hq : 0 < 1-p.g := sub_pos.mpr hg1
  have hz : 0 < 1-p.x := sub_pos.mpr hx1
  have hc0 : 0 < p.g+(1-p.g)*p.x := by positivity
  have hc1 : p.g+(1-p.g)*p.x < 1 := by nlinarith [mul_pos hq hz]
  have hd0 : 0 < 1-p.g+p.g*p.x := by positivity
  have hd1 : 1-p.g+p.g*p.x < 1 := by nlinarith [mul_pos hg0 hz]
  refine ⟨mul_pos hl20 hc0, ?_, mul_pos hl30 hd0, ?_, ?_, ?_⟩
  · change p.l₂*(p.g+(1-p.g)*p.x) < 1
    nlinarith [mul_lt_mul_of_pos_left hc1 hl20]
  · change p.l₃*(1-p.g+p.g*p.x) < 1
    nlinarith [mul_lt_mul_of_pos_left hd1 hl30]
  · change 0 < p.x*p.l₂*p.l₃
    positivity
  · rw [delta_observe]
    positivity

theorem radius_pos (p : Parameters) (hp : Stochastic p) : 0 < radius p := by
  rcases hp with ⟨hg0,hg1,hx0,hx1,hl10,hl11,hl20,hl21,hl30,hl31,hh10,hh11,hh20,hh21⟩
  rw [radius_eq]
  exact mul_pos (mul_pos hl30 hg0) (sub_pos.mpr hx1)

theorem observe_feasible (p : Parameters) (hp : Stochastic p) :
    Feasible (observe p) (radius p) := by
  have hD := (observe_basic p hp).2.2.2.2.2
  have hr := radius_pos p hp
  rcases hp with ⟨hg0,hg1,hx0,hx1,hl10,hl11,hl20,hl21,hl30,hl31,hh10,hh11,hh20,hh21⟩
  unfold Feasible
  simp only [U_observe, V_observe, P_observe, H₁_observe, H₂_observe]
  refine ⟨hr, ?_, hl31, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hl21) hr]
  · positivity
  · nlinarith [mul_pos (mul_pos hr hD) (sub_pos.mpr hl11)]
  · positivity
  · calc
      delta (observe p)*(p.l₁*p.l₂*p.h₁*radius p^3) =
          (radius p*(radius p*delta (observe p)*p.l₁)*(p.l₂*radius p))*p.h₁ := by ring
      _ ≤ (radius p*(radius p*delta (observe p)*p.l₁)*(p.l₂*radius p))*1 :=
        mul_le_mul_of_nonneg_left hh11 (by positivity)
      _ = _ := by ring
  · positivity
  · calc
      radius p*(p.l₁*p.l₃*p.h₂*delta (observe p)^2) =
          ((radius p*delta (observe p)*p.l₁)*p.l₃*delta (observe p))*p.h₂ := by ring
      _ ≤ ((radius p*delta (observe p)*p.l₁)*p.l₃*delta (observe p))*1 :=
        mul_le_mul_of_nonneg_left hh21 (by positivity)
      _ = _ := by ring

theorem recover_stochastic (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : Stochastic (recover o r) := by
  rcases ho with ⟨hc0,hc1,hd0,hd1,hf0,hD⟩
  rcases hr with ⟨hr0,hUr,hV1,hP0,hPrD,hH10,hH1up,hH20,hH2up⟩
  have hU : 0 < U o r := by unfold U; positivity
  have hV : 0 < V o r := by unfold V; positivity
  have hW : 0 < W o r := by rw [W_split]; positivity
  have hg1 : U o r*r < W o r := by
    rw [W_split]
    linarith [mul_pos hD hV]
  have hx1 : o.f*r < U o r*V o r := by
    unfold W at hW
    linarith
  unfold Stochastic recover
  exact ⟨div_pos (mul_pos hU hr0) hW, (div_lt_one hW).2 hg1,
    div_pos (mul_pos hf0 hr0) (mul_pos hU hV), (div_lt_one (mul_pos hU hV)).2 hx1,
    div_pos hP0 (mul_pos hr0 hD), (div_lt_one (mul_pos hr0 hD)).2 hPrD,
    div_pos hU hr0, (div_lt_one hr0).2 hUr, hV, hV1,
    div_pos (mul_pos hD hH10) (by positivity), (div_le_one (by positivity)).2 hH1up,
    div_pos (mul_pos hr0 hH20) (by positivity), (div_le_one (by positivity)).2 hH2up⟩

/-- The certificate's admissible search interval is explicitly bounded by data. -/
theorem feasible_interval (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : delta o/(1-o.c) < r ∧ r < 1-o.d := by
  rcases ho with ⟨hc0,hc1,hd0,hd1,hf0,hD⟩
  rcases hr with ⟨hr0,hUr,hV1,hP0,hPrD,hH10,hH1up,hH20,hH2up⟩
  constructor
  · apply (div_lt_iff₀ (sub_pos.mpr hc1)).2
    unfold U at hUr
    nlinarith
  · unfold V at hV1
    linarith

/-- The exact six polynomial sign tests on the explicit bounded interval. -/
theorem feasible_signs (o : Coordinates) (r : ℝ) (ho : Basic o) :
    Feasible o r ↔
      delta o/(1-o.c) < r ∧ r < 1-o.d ∧
      0 < P o r ∧ 0 < r*delta o-P o r ∧
      0 < H₁ o r ∧ 0 ≤ r*P o r*U o r-delta o*H₁ o r ∧
      0 < H₂ o r ∧ 0 ≤ P o r*V o r*delta o-r*H₂ o r := by
  constructor
  · intro hr
    have hi := feasible_interval o r ho hr
    rcases hr with ⟨hr0,hUr,hV1,hP0,hPrD,hH10,hH1up,hH20,hH2up⟩
    exact ⟨hi.1,hi.2,hP0,sub_pos.mpr hPrD,hH10,
      sub_nonneg.mpr hH1up,hH20,sub_nonneg.mpr hH2up⟩
  · rintro ⟨hlo,hhi,hP0,hP1,hH10,hH11,hH20,hH21⟩
    have hc1 := ho.2.1
    have hD0 := ho.2.2.2.2.2
    have hlo0 := div_pos hD0 (sub_pos.mpr hc1)
    have hr0 : 0 < r := lt_trans hlo0 hlo
    have hu : U o r < r := by
      have h := (div_lt_iff₀ (sub_pos.mpr hc1)).1 hlo
      unfold U
      nlinarith
    have hv : V o r < 1 := by unfold V; linarith
    exact ⟨hr0,hu,hv,hP0,sub_pos.mp hP1,hH10,
      sub_nonneg.mp hH11,hH20,sub_nonneg.mp hH21⟩

end TriangleCoordinates
