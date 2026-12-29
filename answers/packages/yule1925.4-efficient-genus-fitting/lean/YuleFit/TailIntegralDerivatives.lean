module
public import YuleFit.TailNormalization
public import YuleFit.ParameterIntegral
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

lemma local_linear_positive (c x z : ℝ) (hc : 0<c)
    (hx : x ∈ Set.Icc (c-1) (c+1)) (hz : z ∈ Set.Icc (0:ℝ) 1) : 0<1+x*z := by
  by_cases positive : 0≤x
  · nlinarith [mul_nonneg positive hz.1]
  · have ne : 0≤-x := neg_nonneg.mpr (le_of_not_ge positive)
    nlinarith [mul_nonneg ne (sub_nonneg.mpr hz.2),hx.1]

lemma tail_integral_cutoff_gradient (c θ : ℝ) (hc : 0<c) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun x => tailIntegral x θ k)
      (∫ z : ℝ in 0..1,θ*z*(1+c*z)^(θ-1)*(1-z)^k) c := by
  change HasDerivAt (fun x => ∫ z : ℝ in 0..1,(1+x*z)^θ*(1-z)^k) _ c
  apply parameter_integral_derivative 0 1 c zero_le_one
    (fun x z => (1+x*z)^θ*(1-z)^k)
    (fun x z => θ*z*(1+x*z)^(θ-1)*(1-z)^k)
  · intro x
    have power : Continuous (fun z : ℝ => (1+x*z)^θ) :=
      (continuous_const.add (continuous_const.mul continuous_id)).rpow_const (fun _ => Or.inr hθ.le)
    exact (power.mul ((continuous_const.sub continuous_id).pow k)).continuousOn
  · apply continuousOn_of_forall_continuousAt
    intro q hq
    have pos := local_linear_positive c q.1 q.2 hc hq.1 hq.2
    have base : ContinuousAt (fun q : ℝ × ℝ => 1+q.1*q.2) q := by fun_prop
    have power := base.rpow_const (p := θ-1) (Or.inl pos.ne')
    have factor : ContinuousAt (fun q : ℝ × ℝ => θ*q.2) q := continuousAt_const.mul continuousAt_snd
    have geom : ContinuousAt (fun q : ℝ × ℝ => (1-q.2)^k) q :=
      (continuousAt_const.sub continuousAt_snd).pow k
    simpa only [Pi.mul_def] using (factor.mul power).mul geom
  · intro z hz x hx
    have pos := local_linear_positive c x z hc ⟨hx.1.le,hx.2.le⟩ hz
    have base : HasDerivAt (fun x : ℝ => 1+x*z) z x := by
      simpa only [Pi.add_def,id_eq,one_mul,zero_add] using
        (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).mul_const z)
    have deriv := (base.rpow_const (p := θ) (Or.inl pos.ne')).mul_const ((1-z)^k)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using deriv

lemma tail_integral_shape_gradient (c θ : ℝ) (hc : 0<c) (k : ℕ) :
    HasDerivAt (fun x => tailIntegral c x k)
      (∫ z : ℝ in 0..1,(1+c*z)^θ*Real.log (1+c*z)*(1-z)^k) θ := by
  change HasDerivAt (fun x => ∫ z : ℝ in 0..1,(1+c*z)^x*(1-z)^k) _ θ
  apply parameter_integral_derivative 0 1 θ zero_le_one
    (fun x z => (1+c*z)^x*(1-z)^k)
    (fun x z => (1+c*z)^x*Real.log (1+c*z)*(1-z)^k)
  · intro x
    apply continuousOn_of_forall_continuousAt
    intro z hz
    have pos : 0<1+c*z := by nlinarith [mul_nonneg hc.le hz.1]
    have base : ContinuousAt (fun z : ℝ => 1+c*z) z := by fun_prop
    simpa only [Pi.mul_def,Pi.sub_def,Pi.pow_def,id_eq] using
      (base.rpow_const (p := x) (Or.inl pos.ne')).mul ((continuousAt_const.sub continuousAt_id).pow k)
  · apply continuousOn_of_forall_continuousAt
    intro q hq
    have pos : 0<1+c*q.2 := by nlinarith [mul_nonneg hc.le hq.2.1]
    have base : ContinuousAt (fun q : ℝ × ℝ => 1+c*q.2) q := by fun_prop
    have power := base.rpow continuousAt_fst (Or.inl pos.ne')
    have logs := base.log pos.ne'
    have geom : ContinuousAt (fun q : ℝ × ℝ => (1-q.2)^k) q :=
      (continuousAt_const.sub continuousAt_snd).pow k
    simpa only [Pi.mul_def] using (power.mul logs).mul geom
  · intro z hz x _
    have pos : 0<1+c*z := by nlinarith [mul_nonneg hc.le hz.1]
    have deriv := ((hasDerivAt_id x).const_rpow pos).mul_const ((1-z)^k)
    simpa only [id_eq,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using deriv

end YuleFit
