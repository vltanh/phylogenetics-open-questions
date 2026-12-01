module

public import FilteredBinary.SingleModel

@[expose] public section

namespace FilteredBinary.Single

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem X_gt_one (q : Coordinates) (hq : Admissible q) : 1 < X q := by
  dsimp [X]
  apply (lt_div_iff₀ (sub_pos.2 hq.1.x_lt_one)).2
  linarith [hq.1.x_pos]

theorem Y_gt_one (q : Coordinates) (hq : Admissible q) : 1 < Y q := by
  dsimp [Y]
  apply (lt_div_iff₀ (sub_pos.2 hq.1.y_lt_one)).2
  linarith [hq.1.y_pos]

theorem cross_sum (q : Coordinates) : weight q 2+weight q 3=2*base q := by
  dsimp [weight,crossMinusWeight,crossPlusWeight,base]
  ring

theorem h_relation (q : Coordinates) (hq : Admissible q) :
    h q=s q*Y q-r q*X q := by
  have hx : 1-q.x ≠ 0 := ne_of_gt (sub_pos.2 hq.1.x_lt_one)
  have hy : 1-q.y ≠ 0 := ne_of_gt (sub_pos.2 hq.1.y_lt_one)
  dsimp [h,s,r,X,Y,base,leftWeight,rightWeight,leftMiddleWeight,
    rightMinusWeight,rightPlusWeight]
  field_simp [hx,hy]
  <;> ring

theorem fiberY_at_X (q : Coordinates) (hq : Admissible q) : fiberY q (X q)=Y q := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  dsimp [fiberY]
  rw [h_relation q hq]
  field_simp [hs]
  <;> ring

theorem chart_at (q : Coordinates) (hq : Admissible q) :
    chart (r q) (s q) (t q) (delta q) (k q) (X q) (Y q)=q := by
  have hx : 1-q.x ≠ 0 := ne_of_gt (sub_pos.2 hq.1.x_lt_one)
  have hy : 1-q.y ≠ 0 := ne_of_gt (sub_pos.2 hq.1.y_lt_one)
  ext <;> dsimp [chart,X,Y,r,s,t,delta,k,base,leftWeight,rightWeight,
    leftMiddleWeight,rightMinusWeight,rightPlusWeight,crossMinusWeight,crossPlusWeight] <;>
    field_simp [hx,hy] <;> ring

theorem fiber_at_X (q : Coordinates) (hq : Admissible q) : fiber q (X q)=q := by
  unfold fiber
  rw [fiberY_at_X q hq]
  exact chart_at q hq

theorem chart_weights (R S T D K z w : ℝ) (hz : z+1 ≠ 0) (hw : w+1 ≠ 0)
    (i : Fin 10) :
    weight (chart R S T D K z w) i = base (chart R S T D K z w) *
      (![T+S*w-R*z,R,1-D,1+D,R,1-D,1+D,S+K,S-K,T-S*w+R*z] : Fin 10 → ℝ) i := by
  fin_cases i <;> dsimp [weight,leftWeight,rightWeight,leftMiddleWeight,
    rightMinusWeight,rightPlusWeight,crossMinusWeight,crossPlusWeight,base,chart] <;>
    field_simp [hz,hw] <;> ring

theorem original_weights (q : Coordinates) (hq : Admissible q) (i : Fin 10) :
    weight q i = base q *
      (![t q+h q,r q,1-delta q,1+delta q,r q,1-delta q,1+delta q,
        s q+k q,s q-k q,t q-h q] : Fin 10 → ℝ) i := by
  have hd : base q ≠ 0 := ne_of_gt (base_pos q hq.1)
  fin_cases i <;> dsimp [weight,r,s,t,h,delta,k] <;> field_simp [hd] <;>
    dsimp [leftWeight,rightWeight,leftMiddleWeight,rightMinusWeight,rightPlusWeight,
      crossMinusWeight,crossPlusWeight,base] <;> ring

theorem base_chart_ne_zero (R S T D K z w : ℝ) (hz : 1 < z) (hw : 1 < w) :
    base (chart R S T D K z w) ≠ 0 := by
  have hz0 : z+1 ≠ 0 := by linarith
  have hw0 : w+1 ≠ 0 := by linarith
  have heq : base (chart R S T D K z w)=4/((z+1)*(w+1)) := by
    dsimp [base,chart]
    field_simp [hz0,hw0]
    <;> ring
  rw [heq]
  exact div_ne_zero (by norm_num) (mul_ne_zero hz0 hw0)

theorem observation_fiber (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    coordinateObservation (fiber q z)=coordinateObservation q := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  have hz0 : z+1 ≠ 0 := by linarith
  have hw0 : fiberY q z+1 ≠ 0 := by linarith
  have hr : s q*fiberY q z-r q*z=h q := by
    dsimp [fiberY]
    field_simp [hs]
    <;> ring
  have hwts (i : Fin 10) : weight (fiber q z) i =
      base (fiber q z)*(weight q i/base q) := by
    rw [original_weights q hq i]
    have hd : base q ≠ 0 := ne_of_gt (base_pos q hq.1)
    rw [mul_div_cancel_left₀ _ hd]
    unfold fiber
    rw [chart_weights _ _ _ _ _ _ _ hz0 hw0 i]
    congr 1
    have hleft : t q+s q*fiberY q z-r q*z=t q+h q := by linarith
    have hright : t q-s q*fiberY q z+r q*z=t q-h q := by linarith
    rw [hleft,hright]
  have hd' : base (fiber q z) ≠ 0 := base_chart_ne_zero _ _ _ _ _ _ _ hz hw
  have hd : base q ≠ 0 := ne_of_gt (base_pos q hq.1)
  funext i
  simp only [coordinateObservation,hwts,← Finset.mul_sum,← Finset.sum_div]
  rw [mul_div_mul_left _ _ hd',div_div_div_cancel_right₀ hd]

theorem observable_ratio (q : Coordinates) (hq : Admissible q) (i : Fin 10) :
    coordinateObservation q i /
      ((coordinateObservation q 2+coordinateObservation q 3)/2) = weight q i/base q := by
  have hn : (∑ j : Fin 10, weight q j) ≠ 0 := ne_of_gt (weight_sum_pos q hq)
  have hd : base q ≠ 0 := ne_of_gt (base_pos q hq.1)
  simp only [coordinateObservation]
  rw [← add_div,cross_sum]
  field_simp [hn,hd]
  <;> ring

theorem data_eq_of_observation_eq (q q' : Coordinates) (hq : Admissible q)
    (hq' : Admissible q') (heq : coordinateObservation q'=coordinateObservation q) :
    r q'=r q ∧ s q'=s q ∧ t q'=t q ∧ h q'=h q ∧
      delta q'=delta q ∧ k q'=k q := by
  have ratios (i : Fin 10) : weight q' i/base q'=weight q i/base q := by
    rw [← observable_ratio q' hq' i,← observable_ratio q hq i,heq]
  have hL : leftWeight q'/base q'=leftWeight q/base q := ratios 0
  have hR : rightWeight q'/base q'=rightWeight q/base q := ratios 9
  have hDm : crossMinusWeight q'/base q'=crossMinusWeight q/base q := ratios 2
  have hDp : crossPlusWeight q'/base q'=crossPlusWeight q/base q := ratios 3
  have hQm : rightMinusWeight q'/base q'=rightMinusWeight q/base q := ratios 7
  have hQp : rightPlusWeight q'/base q'=rightPlusWeight q/base q := ratios 8
  refine ⟨ratios 1,?_,?_,?_,?_,?_⟩
  · calc
      s q'=(rightMinusWeight q'/base q'+rightPlusWeight q'/base q')/2 := by dsimp [s]; ring
      _=(rightMinusWeight q/base q+rightPlusWeight q/base q)/2 := by rw [hQm,hQp]
      _=s q := by dsimp [s]; ring
  · calc
      t q'=(leftWeight q'/base q'+rightWeight q'/base q')/2 := by dsimp [t]; ring
      _=(leftWeight q/base q+rightWeight q/base q)/2 := by rw [hL,hR]
      _=t q := by dsimp [t]; ring
  · calc
      h q'=(leftWeight q'/base q'-rightWeight q'/base q')/2 := by dsimp [h]; ring
      _=(leftWeight q/base q-rightWeight q/base q)/2 := by rw [hL,hR]
      _=h q := by dsimp [h]; ring
  · calc
      delta q'=(crossPlusWeight q'/base q'-crossMinusWeight q'/base q')/2 := by dsimp [delta]; ring
      _=(crossPlusWeight q/base q-crossMinusWeight q/base q)/2 := by rw [hDp,hDm]
      _=delta q := by dsimp [delta]; ring
  · calc
      k q'=(rightMinusWeight q'/base q'-rightPlusWeight q'/base q')/2 := by dsimp [k]; ring
      _=(rightMinusWeight q/base q-rightPlusWeight q/base q)/2 := by rw [hQm,hQp]
      _=k q := by dsimp [k]; ring

theorem exact_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q') :
    coordinateObservation q'=coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q'=fiber q z := by
  constructor
  · intro heq
    obtain ⟨hr,hs,ht,hh,hd,hk⟩ := data_eq_of_observation_eq q q' hq hq' heq
    have hY : fiberY q (X q')=Y q' := by
      rw [← fiberY_at_X q' hq']
      simp only [fiberY,hr,hs,hh]
    refine ⟨X q',X_gt_one q' hq',?_,?_⟩
    · rw [hY]
      exact Y_gt_one q' hq'
    · calc
        q'=fiber q' (X q') := (fiber_at_X q' hq').symm
        _=fiber q (X q') := by simp only [fiber,fiberY,hr,hs,ht,hh,hd,hk]
  · rintro ⟨z,hz,hw,rfl⟩
    exact observation_fiber q hq z hz hw

theorem compatible_chart_iff (R S T D K z w : ℝ) (hz : z+1 ≠ 0) (hw : w+1 ≠ 0) :
    Compatible (chart R S T D K z w) ↔ D*R*z+K*w=K*R+D*T := by
  have hdiff : (chart R S T D K z w).B*(chart R S T D K z w).F-
      (chart R S T D K z w).E*(chart R S T D K z w).C =
      2*(K*R+D*T-D*R*z-K*w)/((z+1)*(w+1)^2) := by
    dsimp [chart]
    field_simp [hz,hw]
    <;> ring
  have hd0 : (z+1)*(w+1)^2 ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hw)
  unfold Compatible
  rw [← sub_eq_zero,hdiff]
  simp only [div_eq_zero_iff,hd0,or_false,mul_eq_zero,
    show (2 : ℝ) ≠ 0 by norm_num,false_or]
  constructor <;> intro heq <;> linarith

theorem compatibility_relation (q : Coordinates) (hq : Admissible q) :
    delta q*r q*X q+k q*Y q=k q*r q+delta q*t q := by
  have hz : X q+1 ≠ 0 := by linarith [X_gt_one q hq]
  have hw : Y q+1 ≠ 0 := by linarith [Y_gt_one q hq]
  apply (compatible_chart_iff _ _ _ _ _ _ _ hz hw).1
  rw [chart_at q hq]
  exact hq.2

theorem recover_X (q : Coordinates) (hq : Admissible q) (hd : determinant q ≠ 0) :
    X q=(s q*(k q*r q+delta q*t q)-k q*h q)/(r q*determinant q) := by
  have hr : r q ≠ 0 := ne_of_gt (data_positive q hq).2.1
  have h1 := congrArg (fun v : ℝ => s q*v) (compatibility_relation q hq)
  have h2 := congrArg (fun v : ℝ => k q*v) (h_relation q hq)
  apply (eq_div_iff (mul_ne_zero hr hd)).2
  dsimp [determinant]
  nlinarith only [h1,h2]

theorem nondegenerate_injective (q q' : Coordinates) (hq : Admissible q)
    (hq' : Admissible q') (hd : determinant q ≠ 0)
    (heq : coordinateObservation q'=coordinateObservation q) : q'=q := by
  obtain ⟨hr,hs,ht,hh,hdelta,hk⟩ := data_eq_of_observation_eq q q' hq hq' heq
  have hdet : determinant q'=determinant q := by simp only [determinant,hk,hdelta,hs]
  have hd' : determinant q' ≠ 0 := by rw [hdet]; exact hd
  have hX : X q'=X q := by
    rw [recover_X q' hq' hd',recover_X q hq hd,hr,hs,ht,hh,hdelta,hk,hdet]
  calc
    q'=fiber q' (X q') := (fiber_at_X q' hq').symm
    _=fiber q (X q) := by simp only [fiber,fiberY,hr,hs,ht,hh,hdelta,hk,hX]
    _=q := fiber_at_X q hq

theorem degenerate_compatible (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) (z : ℝ) (hz : 1 < z) (hw : 1 < fiberY q z) :
    Compatible (fiber q z) := by
  have hz0 : z+1 ≠ 0 := by linarith
  have hw0 : fiberY q z+1 ≠ 0 := by linarith
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  unfold fiber
  apply (compatible_chart_iff _ _ _ _ _ _ _ hz0 hw0).2
  have h1 := congrArg (fun v : ℝ => s q*v) (compatibility_relation q hq)
  have h2 := congrArg (fun v : ℝ => k q*v) (h_relation q hq)
  have hzero0 := congrArg (fun v : ℝ => v*(r q*X q)) hd
  have hzeroz := congrArg (fun v : ℝ => v*(r q*z)) hd
  dsimp [determinant] at hzero0 hzeroz
  dsimp [fiberY]
  field_simp [hs]
  nlinarith only [h1,h2,hzero0,hzeroz]

theorem fiber_x_injective (q : Coordinates) {z w : ℝ} (hz : 1 < z) (hw : 1 < w)
    (heq : (fiber q z).x=(fiber q w).x) : z=w := by
  have hz0 : z+1 ≠ 0 := by linarith
  have hw0 : w+1 ≠ 0 := by linarith
  dsimp [fiber,chart] at heq
  have hc := (div_eq_div_iff hz0 hw0).1 heq
  nlinarith [hc]

theorem determinant_factor (p : GenericEdges) (hp : ValidGenericEdges p) :
    determinant (coordinates p)=
      2*p.v*(p.d-p.e)*(p.c*(1+p.a^2)-p.a*p.u*(1+p.c^2))/
        ((1-p.a^2)*(1-p.d*p.e)) := by
  rcases hp with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1,hu,hu1,hv,hv1⟩
  have hx : 1-p.a^2 ≠ 0 := by nlinarith
  have hy : 1-p.d*p.e ≠ 0 := by
    have hde : p.d*p.e < 1 := by
      calc p.d*p.e < p.d*1 := mul_lt_mul_of_pos_left he1 hd
           _ < 1 := by simpa using hd1
    linarith
  dsimp [determinant,k,delta,s,base,coordinates,crossPlusWeight,
    crossMinusWeight,rightMinusWeight,rightPlusWeight]
  field_simp [hx,hy]
  <;> ring

theorem determinant_ne_zero_iff (p : GenericEdges) (hp : ValidGenericEdges p) :
    determinant (coordinates p) ≠ 0 ↔
      p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2) := by
  have hp' := hp
  rcases hp' with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1,hu,hu1,hv,hv1⟩
  have hx : 1-p.a^2 ≠ 0 := by nlinarith
  have hy : 1-p.d*p.e ≠ 0 := by
    have hde : p.d*p.e < 1 := by
      calc p.d*p.e < p.d*1 := mul_lt_mul_of_pos_left he1 hd
           _ < 1 := by simpa using hd1
    linarith
  rw [determinant_factor p hp]
  constructor
  · intro hnonzero
    have hn : 2*p.v*(p.d-p.e)*(p.c*(1+p.a^2)-p.a*p.u*(1+p.c^2)) ≠ 0 := by
      intro heq
      apply hnonzero
      rw [heq,zero_div]
    constructor
    · intro hde
      apply hn
      rw [hde,sub_self,mul_zero,zero_mul]
    · intro hcrit
      apply hn
      rw [hcrit,sub_self,mul_zero]
  · rintro ⟨hde,hcrit⟩
    have hc0 : p.c*(1+p.a^2)-p.a*p.u*(1+p.c^2) ≠ 0 := by
      intro heq
      apply hcrit
      linarith
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hv))
        (sub_ne_zero.mpr hde)) hc0) (mul_ne_zero hx hy)

end FilteredBinary.Single
