import ThreeStateFitch.Cone

namespace ThreeStateFitch
open Set
noncomputable section

lemma cubic_strictMono : StrictMonoOn cubic (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hpos : 0 < 2*(b^2+a*b+a^2)+3*(a+b)+1 := by positivity
  have hid : cubic b-cubic a =
      (b-a)*(2*(b^2+a*b+a^2)+3*(a+b)+1) := by unfold cubic; ring
  have : 0 < cubic b-cubic a := by rw [hid]; exact mul_pos (sub_pos.mpr hab) hpos
  linarith

lemma cubic_unique {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hfr : cubic r=0) (hfs : cubic s=0) : r=s := by
  exact cubic_strictMono.injOn hr hs (hfr.trans hfs.symm)

lemma equilibriumData_exists : ∃ r w, equilibriumData r w := by
  have hc : ContinuousOn cubic (Icc (29/50:ℝ) (7/12)) := by
    unfold cubic
    fun_prop
  have hrange : (0:ℝ) ∈ Icc (cubic (29/50)) (cubic (7/12)) := by
    norm_num [cubic]
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (29/50:ℝ) ≤ 7/12) hc hrange
  have hwc : ContinuousOn (fun w : ℝ => w^2+(1+r)*w-(1+r)) (Icc (1/2) 1) := by
    fun_prop
  have hwRange : (0:ℝ) ∈ Icc ((1/2:ℝ)^2+(1+r)*(1/2)-(1+r))
      ((1:ℝ)^2+(1+r)*1-(1+r)) := by
    constructor <;> nlinarith [hr.1]
  obtain ⟨w, hw, hwroot⟩ := intermediate_value_Icc
    (by norm_num : (1/2:ℝ) ≤ 1) hwc hwRange
  exact ⟨r,w,hr.1,hr.2,hroot,hw.1,hw.2,hwroot⟩

lemma denominator_bounds {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) :
    5 ≤ denominator r ∧ denominator r ≤ 11/2 := by
  unfold denominator
  have hpos : 0 ≤ r*(1-r) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith [sq_nonneg (r-1/2)]

lemma equilibrium_coordinates {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) :
    0 < x (equilibrium r) ∧ good (equilibrium r) ∧
    ratio (equilibrium r)=r := by
  have hD := denominator_bounds hr hr'
  have hpos : 0 < denominator r := by linarith
  have hne : denominator r ≠ 0 := ne_of_gt hpos
  have hn : 0 ≤ 2-r-2*r^2 := by
    have hprod : 0 ≤ (7/12-r)*(7/12+r) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hnorm : 3*(1/denominator r)+3*(r/denominator r)+(2-r-2*r^2)/denominator r=1 := by
    field_simp [hne]
    unfold denominator
    ring
  have hUlo : 1/4 ≤ 1/denominator r+r/denominator r := by
    rw [← add_div, le_div_iff₀ hpos]
    unfold denominator
    nlinarith [sq_nonneg r]
  have hyx : r/denominator r ≤ 2*(1/denominator r) := by
    calc
      r/denominator r ≤ 2/denominator r :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
      _ = 2*(1/denominator r) := by ring
  have hphysical : physical (equilibrium r) := by
    dsimp [physical,equilibrium,x,y,z,d,e]
    simpa only [mul_zero,zero_div,add_zero,sub_zero] using
      (show (0 ≤ 1/denominator r ∧ 0 ≤ 1/denominator r ∧
        0 ≤ r/denominator r ∧ 0 ≤ r/denominator r ∧
        0 ≤ (2-r-2*r^2)/denominator r ∧
        3*(1/denominator r)+3*(r/denominator r)+(2-r-2*r^2)/denominator r=1) from
      ⟨(one_div_pos.mpr hpos).le,(one_div_pos.mpr hpos).le,
      div_nonneg (by linarith) hpos.le,div_nonneg (by linarith) hpos.le,
      div_nonneg hn hpos.le,hnorm⟩)
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 1/denominator r
    exact one_div_pos.mpr hpos
  · refine ⟨hphysical, ?_, ?_, ?_, ?_⟩
    · norm_num [equilibrium,e]
    · norm_num [equilibrium,d,e]
    · exact hyx
    · exact hUlo
  · change (r/denominator r)/(1/denominator r)=r
    field_simp [hne]

/-- The positive blind equilibrium is independent of the edge parameter. -/
theorem equilibrium_fixed {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12)
    (hroot : cubic r=0) (θ : ℝ) : next θ (equilibrium r)=equilibrium r := by
  have hD : denominator r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds hr hr').1)
  funext i
  fin_cases i <;> simp [next,equilibrium,x,y,z,d,e]
  all_goals field_simp [hD]
  all_goals unfold denominator cubic at *
  all_goals nlinarith [hroot]

def ratioDen (v : ℝ) : ℝ := 1+4*v+2*v^2
def ratioH (r v : ℝ) : ℝ := (1-2*r)*(v+r)-4*r

def ratioStep (a c v : ℝ) : ℝ :=
  (a*(2+v^2)+2*c*v)/(a*ratioDen v+2*c)

def logisticCoeff (v : ℝ) : ℝ := 3+2*v/(1+v)^2

lemma ratio_factor {r a c v : ℝ} (hroot : cubic r=0)
    (hden : a*ratioDen v+2*c ≠ 0) :
    ratioStep a c v-r =
      (v-r)*(2*c+a*ratioH r v)/(a*ratioDen v+2*c) := by
  unfold ratioStep
  field_simp [hden]
  unfold cubic ratioDen ratioH at *
  linear_combination -a*hroot

lemma ratio_factor_bounds {r a c v : ℝ}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12)
    (ha : 1/12 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (hv : 1/3 ≤ v) (hv' : v ≤ 2) :
    |(2*c+a*ratioH r v)/(a*ratioDen v+2*c)| ≤ 49/50 := by
  have ha0 : 0 < a := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hD : 1 ≤ ratioDen v := by unfold ratioDen; nlinarith [sq_nonneg v]
  have hH : ratioH r v ≤ 0 := by
    unfold ratioH
    have hmul : (1-2*r)*(v+r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hmargin : 0 ≤ ratioH r v+(49/50)*ratioDen v := by
    have h1 : 0 ≤ (v-1/3)*((49/25)*(v+1/3)+563/150) :=
      mul_nonneg (sub_nonneg.mpr hv) (by positivity)
    have h2 : 0 ≤ (7/12-r)*(2*v+3+2*(r+7/12)) :=
      mul_nonneg (sub_nonneg.mpr hr') (by linarith)
    have hid : ratioH r v+(49/50)*ratioDen v =
        (v-1/3)*((49/25)*(v+1/3)+563/150) +
        (7/12-r)*(2*v+3+2*(r+7/12))+11/600 := by
      unfold ratioH ratioDen
      ring
    linarith
  have hDv : 0 < ratioDen v := by linarith
  have hden : 0 < a*ratioDen v+2*c := by positivity
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hden).mpr
    have hm : 0 ≤ a*(ratioH r v+(49/50)*ratioDen v) := mul_nonneg ha0.le hmargin
    nlinarith
  · apply (div_le_iff₀ hden).mpr
    have hm : a*ratioH r v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hH
    have hmd : a ≤ a*ratioDen v := le_mul_of_one_le_right ha0.le hD
    nlinarith

lemma ratio_contraction {r a c v : ℝ}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (ha : 1/12 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (hv : 1/3 ≤ v) (hv' : v ≤ 2) :
    |ratioStep a c v-r| ≤ (49/50)*|v-r| := by
  have hden : a*ratioDen v+2*c ≠ 0 := by
    apply ne_of_gt
    unfold ratioDen
    have ha0 : 0 < a := by linarith
    have hv0 : 0 ≤ v := by linarith
    positivity
  rw [ratio_factor hroot hden, mul_div_assoc, abs_mul]
  have h := ratio_factor_bounds hr hr' ha hc hc' hv hv'
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (v-r))]

lemma logistic_bounds {v : ℝ} (hv : 0 ≤ v) :
    3 ≤ logisticCoeff v ∧ logisticCoeff v ≤ 7/2 := by
  have hp : 0 < (1+v)^2 := sq_pos_of_pos (by linarith)
  constructor
  · unfold logisticCoeff
    have h : 0 ≤ 2*v/(1+v)^2 := div_nonneg (by positivity) hp.le
    linarith
  · unfold logisticCoeff
    have h : 2*v/(1+v)^2 ≤ 1/2 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [sq_nonneg (v-1)]
    linarith

lemma logistic_lipschitz {r v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 2) :
    |logisticCoeff v-logisticCoeff r| ≤ 2*|v-r| := by
  have hpr : 0 < (1+r)^2 := sq_pos_of_pos (by linarith)
  have hpv : 0 < (1+v)^2 := sq_pos_of_pos (by linarith)
  have hvr : 0 ≤ v*r := mul_nonneg hv hr
  have hvr' : v*r ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hr' hv]
  have hh : |1-v*r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hid : logisticCoeff v-logisticCoeff r =
      2*(v-r)*(1-v*r)/((1+v)^2*(1+r)^2) := by
    unfold logisticCoeff
    field_simp [ne_of_gt (show 0 < 1+v by linarith),
      ne_of_gt (show 0 < 1+r by linarith)]
    ring
  have hden : 1 ≤ (1+v)^2*(1+r)^2 := by
    have h1 : 1 ≤ (1+v)^2 := by nlinarith
    have h2 : 1 ≤ (1+r)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  rw [hid,abs_div,abs_mul,abs_mul,abs_of_pos (mul_pos hpv hpr)]
  norm_num
  apply (div_le_iff₀ (mul_pos hpv hpr)).mpr
  have hscale := mul_le_mul_of_nonneg_left hden
    (by positivity : 0 ≤ 2*|v-r|)
  nlinarith [abs_nonneg (v-r),hscale,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*|v-r|)]

lemma logistic_equilibrium {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12)
    (hroot : cubic r=0) : logisticCoeff r*total (equilibrium r)=1 := by
  have hD : denominator r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds hr hr').1)
  have hr1 : 1+r ≠ 0 := by linarith
  have hid : logisticCoeff r*total (equilibrium r) =
      1+cubic r/((1+r)*denominator r) := by
    dsimp [logisticCoeff,total,equilibrium,x,y]
    field_simp [hD,hr1]
    unfold denominator cubic
    ring
  rw [hid,hroot]
  simp

/-- Algebraic characterization of the positive signal eigenvalue; no floating-point input. -/
theorem perron_identities {r w : ℝ} (h : equilibriumData r w) :
    let s := equilibrium r
    let k := multiplier r w
    2*(x s+2*y s+z s)+w*(2*x s)=k ∧
    2*(x s+y s)+w*(2*(y s+z s))=k*w ∧ 1<k ∧ k≤2 := by
  rcases h with ⟨hr,hr',hroot,hw,hw',hwroot⟩
  have hD := denominator_bounds hr hr'
  have hDpos : 0 < denominator r := by linarith
  have hDne : denominator r ≠ 0 := ne_of_gt hDpos
  have hk : multiplier r w=2*(3+r-2*r^2+w)/denominator r := by
    dsimp [multiplier,equilibrium,x,y,z]
    field_simp [hDne]
    ring
  dsimp
  refine ⟨by unfold multiplier; ring, ?_, ?_, ?_⟩
  · dsimp [multiplier,equilibrium,x,y,z]
    field_simp [hDne]
    nlinarith [hwroot]
  · rw [hk]
    apply (lt_div_iff₀ hDpos).mpr
    unfold denominator
    have hrprod : 0 ≤ (7/12-r)*(7/12+r) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [hk]
    apply (div_le_iff₀ hDpos).mpr
    unfold denominator
    nlinarith

end
end ThreeStateFitch
