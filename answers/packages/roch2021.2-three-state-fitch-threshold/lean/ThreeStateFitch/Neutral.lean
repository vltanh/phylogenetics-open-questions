import ThreeStateFitch.Algebra

namespace ThreeStateFitch
noncomputable section

lemma iterate_add (θ : ℝ) (a b : ℕ) (m : Message) :
    iterate θ (a+b) m=iterate θ a (iterate θ b m) := by
  induction a with
  | zero => simp [iterate]
  | succ a ih => simp only [Nat.succ_add,iterate,ih]

lemma trajectory_iterate (θ : ℝ) (n : ℕ) : trajectory θ n=iterate θ n initial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trajectory,iterate,ih]

lemma iterate_good {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m) (n : ℕ) :
    good (iterate θ n m) := by
  induction n with
  | zero => exact hm
  | succ n ih => exact good_next hθ hθ' ih

lemma blind_next_zero {θ : ℝ} {m : Message} (hd : d m=0) (he : e m=0) :
    d (next θ m)=0 ∧ e (next θ m)=0 := by
  constructor <;> simp only [d_next,e_next,hd,he] <;> ring

lemma blind_iterate_zero (θ : ℝ) (m : Message) (n : ℕ) :
    d (iterate θ n (blind m))=0 ∧ e (iterate θ n (blind m))=0 := by
  induction n with
  | zero => simp [iterate,blind,d,e]
  | succ n ih => exact blind_next_zero ih.1 ih.2

lemma neutral_ratio {θ : ℝ} {m : Message} (hm : good m)
    (hd : d m=0) (he : e m=0) :
    ratio (next θ m)=ratioStep (x m) (z m) (ratio m) := by
  have hb := good_bounds hm
  have hx : 0 < x m := by linarith [hb.1]
  have hy : 0 ≤ y m := hb.2.1
  have hz : 0 ≤ z m := hb.2.2.1
  have hX : 0 < (x m)^2+4*x m*y m+2*x m*z m+2*(y m)^2 := by positivity
  have hv : 0 ≤ ratio m := hb.2.2.2.2.2.2.2.2.2.1
  have hD : 0 < x m*ratioDen (ratio m)+2*z m := by
    unfold ratioDen
    positivity
  simp only [ratio,ratioStep,x_next,y_next,hd,he,pow_zero,mul_zero,sub_zero,zero_sub,
    zero_div,add_zero]
  unfold ratioDen
  field_simp [ne_of_gt hx,ne_of_gt hX,ne_of_gt hD]
  ring

lemma neutral_total {θ : ℝ} {m : Message} (hm : good m)
    (hd : d m=0) (he : e m=0) :
    total (next θ m)=2*total m-logisticCoeff (ratio m)*(total m)^2 := by
  have hb := good_bounds hm
  have hx : 0 < x m := by linarith [hb.1]
  have hy := hb.2.1
  have hU : 0 < x m+y m := by linarith [hm.2.2.2.2]
  rw [total_next hm.1.2.2.2.2.2,hd,he]
  simp only [mul_zero,zero_div,add_zero]
  unfold logisticCoeff ratio total
  field_simp [ne_of_gt hx,ne_of_gt hU]
  ring

/-- Every neutral iterate enters the ratio interval in one step. -/
lemma neutral_entry {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m)
    (hd : d m=0) (he : e m=0) : 1/3 ≤ ratio (next θ m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have hb := good_bounds hm
  have hg := good_next hθ hθ' hm
  have hxnext : 0 < x (next θ m) := by linarith [(good_bounds hg).1]
  have hid : 3*y (next θ m)-x (next θ m) =
      5*(x m)^2-4*x m*y m+(y m)^2+6*y m*z m-2*x m*z m := by
    simp only [x_next,y_next,hd,he]
    ring
  have hnonneg : 0 ≤ 5*(x m)^2-4*x m*y m+(y m)^2+6*y m*z m-2*x m*z m := by
    by_cases hxy : x m ≤ 3*y m
    · have hz : 0 ≤ 2*z m*(3*y m-x m) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
      nlinarith [sq_nonneg (y m-2*x m),sq_nonneg (x m)]
    · have hxy' : y m ≤ x m/3 := by linarith
      have hx : 3/16 ≤ x m := by linarith [hm.2.2.2.2]
      have h1 : 0 ≤ 4*x m*(x m/3-y m) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hxy')
      have h2 : 0 ≤ (11/3)*x m*(x m-3/16) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hx)
      have h3 : 0 ≤ 2*x m*(1/4-z m) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hb.2.2.2.1)
      have h4 : 0 ≤ 6*y m*z m := by positivity
      nlinarith [sq_nonneg (y m)]
  unfold ratio
  apply (le_div_iff₀ hxnext).mpr
  linarith [hid]

lemma neutral_ratio_contract {r θ : ℝ} {m : Message}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hm : good m) (hv : 1/3 ≤ ratio m) (hd : d m=0) (he : e m=0) :
    |ratio (next θ m)-r| ≤ (49/50)*|ratio m-r| := by
  have hb := good_bounds hm
  rw [neutral_ratio hm hd he]
  exact ratio_contraction hr hr' hroot hb.1 hb.2.2.1 hb.2.2.2.1 hv hb.2.2.2.2.2.2.2.2.2.2

lemma neutral_total_contract {r θ : ℝ} {m : Message}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hm : good m) (hd : d m=0) (he : e m=0) :
    |total (next θ m)-total (equilibrium r)| ≤
      (1/2)*|total m-total (equilibrium r)|+(2/9)*|ratio m-r| := by
  have hb := good_bounds hm
  have hs := good_bounds (equilibrium_coordinates hr hr').2.1
  have hc := logistic_bounds (by linarith : 0 ≤ r)
  have hL := logistic_lipschitz (by linarith : 0 ≤ r) (by linarith : r ≤ 1)
    hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2
  have hfix := logistic_equilibrium hr hr' hroot
  have hUlo : 1/4 ≤ total m := hb.2.2.2.2.2.2.2.1
  have hUhi : total m ≤ 1/3 := hb.2.2.2.2.2.2.2.2.1
  have hcLo : 3 ≤ logisticCoeff r := hc.1
  have hcHi : logisticCoeff r ≤ 7/2 := hc.2
  have hcoef : |1-logisticCoeff r*total m| ≤ 1/2 := by
    apply abs_le.mpr
    have h1 : 3/4 ≤ logisticCoeff r*total m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.1)
        (sub_nonneg.mpr hm.2.2.2.2)]
    have h2 : logisticCoeff r*total m ≤ 7/6 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.2)
        (sub_nonneg.mpr hb.2.2.2.2.2.2.2.2.1)]
    constructor <;> linarith
  have hsq : (total m)^2 ≤ 1/9 := by
    nlinarith [sq_nonneg (1/3-total m),hb.2.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.2.1]
  have hid : total (next θ m)-total (equilibrium r) =
      (total m-total (equilibrium r))*(1-logisticCoeff r*total m) -
      (logisticCoeff (ratio m)-logisticCoeff r)*(total m)^2 := by
    rw [neutral_total hm hd he]
    linear_combination -(total m)*hfix
  rw [hid]
  calc
    _ ≤ |total m-total (equilibrium r)| * |1-logisticCoeff r*total m| +
        |logisticCoeff (ratio m)-logisticCoeff r| * (total m)^2 := by
      have hab := abs_sub_le ((total m-total (equilibrium r))*(1-logisticCoeff r*total m)) 0
          ((logisticCoeff (ratio m)-logisticCoeff r)*(total m)^2)
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (total m))] at hab
      exact hab
    _ ≤ (1/2)*|total m-total (equilibrium r)|+(2/9)*|ratio m-r| := by
      have h1 := mul_le_mul_of_nonneg_left hcoef (abs_nonneg (total m-total (equilibrium r)))
      have h2 := mul_le_mul hL hsq (sq_nonneg (total m)) (by positivity : 0 ≤ 2*|ratio m-r|)
      nlinarith

def blindError (r : ℝ) (m : Message) : ℝ :=
  |total m-total (equilibrium r)|+25*|ratio m-r|

lemma blindError_nonneg (r : ℝ) (m : Message) : 0 ≤ blindError r m := by
  unfold blindError
  positivity

lemma blindError_contract {r θ : ℝ} {m : Message}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hm : good m) (hv : 1/3 ≤ ratio m) (hd : d m=0) (he : e m=0) :
    blindError r (next θ m) ≤ (99/100)*blindError r m := by
  have h1 := neutral_ratio_contract (θ := θ) hr hr' hroot hm hv hd he
  have h2 := neutral_total_contract (θ := θ) hr hr' hroot hm hd he
  unfold blindError
  nlinarith [abs_nonneg (total m-total (equilibrium r)),abs_nonneg (ratio m-r)]

lemma blindError_initial_bound {r : ℝ} {m : Message}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hm : good m) : blindError r m ≤ 51 := by
  have hb := good_bounds hm
  have hs := good_bounds (equilibrium_coordinates hr hr').2.1
  have hU : |total m-total (equilibrium r)| ≤ 1/12 := by
    apply abs_le.mpr
    constructor <;> linarith [hb.2.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.1]
  have hv : |ratio m-r| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hb.2.2.2.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.2.2.2]
  unfold blindError
  linarith

lemma baseDistance_le_blindError {r : ℝ} {m : Message}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hm : good m) :
    baseDistance r m ≤ 3*blindError r m := by
  have hb := good_bounds hm
  have hs := good_bounds (equilibrium_coordinates hr hr').2.1
  have hx : x m ≠ 0 := ne_of_gt (by linarith [hb.1])
  have hsx : x (equilibrium r) ≠ 0 := ne_of_gt (equilibrium_coordinates hr hr').1
  have hv : 0 ≤ ratio m := hb.2.2.2.2.2.2.2.2.2.1
  have h1 : 1 ≤ 1+ratio m := by linarith
  have h2 : 1 ≤ 1+r := by linarith
  have hpos1 : 0 < 1+ratio m := by linarith
  have hpos2 : 0 < 1+r := by linarith
  have hUpos : 0 < total m := by linarith [hb.2.2.2.2.2.2.2.1]
  have hxform : x m=total m/(1+ratio m) := by
    apply (eq_div_iff hpos1.ne').mpr
    unfold total ratio
    field_simp [hx]
  have hDpos : 0 < denominator r := by linarith [(denominator_bounds hr hr').1]
  have hsform : x (equilibrium r)=total (equilibrium r)/(1+r) := by
    simp [total,equilibrium,x,y]
    field_simp [ne_of_gt hDpos,ne_of_gt hpos2] <;> ring
  have hident : x m-x (equilibrium r) =
      (total m-total (equilibrium r))/(1+ratio m) +
      total (equilibrium r)*(r-ratio m)/((1+ratio m)*(1+r)) := by
    rw [hxform,hsform]
    field_simp [ne_of_gt hpos1,ne_of_gt hpos2]
    ring
  have hxbound : |x m-x (equilibrium r)| ≤
      |total m-total (equilibrium r)|+(1/3)*|ratio m-r| := by
    rw [hident]
    have hden : 1 ≤ (1+ratio m)*(1+r) := by nlinarith
    have hu0 : 0 ≤ total (equilibrium r) := by linarith [hs.2.2.2.2.2.2.2.1]
    have hu1 : total (equilibrium r) ≤ 1/3 := hs.2.2.2.2.2.2.2.2.1
    calc
      _ ≤ |(total m-total (equilibrium r))/(1+ratio m)| +
          |total (equilibrium r)*(r-ratio m)/((1+ratio m)*(1+r))| := abs_add_le _ _
      _ ≤ |total m-total (equilibrium r)|+(1/3)*|ratio m-r| := by
        rw [abs_div,abs_div,abs_mul,abs_of_nonneg hu0,
          abs_of_pos (by linarith : 0 < 1+ratio m),
          abs_of_pos (by positivity : 0 < (1+ratio m)*(1+r)),abs_sub_comm r]
        have ha : |total m-total (equilibrium r)|/(1+ratio m) ≤
            |total m-total (equilibrium r)| :=
          (div_le_iff₀ (by linarith)).mpr (by nlinarith [abs_nonneg (total m-total (equilibrium r))])
        have hb' : total (equilibrium r)*|ratio m-r|/((1+ratio m)*(1+r)) ≤
            (1/3)*|ratio m-r| := by
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith [abs_nonneg (ratio m-r),mul_le_mul_of_nonneg_right hu1 (abs_nonneg (ratio m-r))]
        linarith
  have hybound : |y m-y (equilibrium r)| ≤
      |total m-total (equilibrium r)|+|x m-x (equilibrium r)| := by
    have hid : y m-y (equilibrium r)=
        (total m-total (equilibrium r))-(x m-x (equilibrium r)) := by unfold total; ring
    rw [hid]
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (total m-total (equilibrium r)) 0 (x m-x (equilibrium r))
  have hzbound : |z m-z (equilibrium r)| = 3*|total m-total (equilibrium r)| := by
    have hn := hm.1.2.2.2.2.2
    have hs' := (equilibrium_coordinates hr hr').2.1.1.2.2.2.2.2
    have hid : z m-z (equilibrium r)= -3*(total m-total (equilibrium r)) := by
      unfold total
      linarith
    rw [hid,abs_mul]
    norm_num
  unfold baseDistance blindError
  apply max_le
  · nlinarith [abs_nonneg (total m-total (equilibrium r)),abs_nonneg (ratio m-r)]
  · apply max_le
    · nlinarith [abs_nonneg (total m-total (equilibrium r)),abs_nonneg (ratio m-r)]
    · nlinarith [abs_nonneg (ratio m-r)]

/-- Explicit uniform attraction of every blind law in the invariant region. -/
theorem blind_uniform_bound {r θ : ℝ}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {m : Message} (hm : good m) (n : ℕ) :
    baseDistance r (iterate θ (n+1) (blind m)) ≤ 200*(99/100:ℝ)^n := by
  have hg : ∀ k, good (iterate θ k (blind m)) :=
    iterate_good hθ hθ' (blind_good hm)
  have he : ∀ k, d (iterate θ k (blind m))=0 ∧ e (iterate θ k (blind m))=0 :=
    blind_iterate_zero θ m
  have hratio : ∀ k, 1/3 ≤ ratio (iterate θ (k+1) (blind m)) := by
    intro k
    exact neutral_entry hθ hθ' (hg k) (he k).1 (he k).2
  have hW : ∀ k, blindError r (iterate θ (k+1) (blind m)) ≤ 51*(99/100:ℝ)^k := by
    intro k
    induction k with
    | zero => simpa using blindError_initial_bound hr hr' (hg 1)
    | succ k ih =>
      have hs := blindError_contract (θ := θ) hr hr' hroot (hg (k+1)) (hratio k) (he (k+1)).1 (he (k+1)).2
      rw [pow_succ]
      apply hs.trans
      nlinarith
  have hbase := baseDistance_le_blindError hr hr' (hg (n+1))
  have hn := hW n
  have hp : 0 ≤ (99/100:ℝ)^n := pow_nonneg (by norm_num) n
  nlinarith

end
end ThreeStateFitch
