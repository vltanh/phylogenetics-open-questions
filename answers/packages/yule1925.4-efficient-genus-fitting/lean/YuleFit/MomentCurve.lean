module
public import YuleFit.MomentIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology

def momentShapeBound (f : ℝ) := f/(1-f)
def momentBase (f θ : ℝ) := f-(1-f)*θ
def momentCutoff (f θ : ℝ) := (momentBase f θ)^(1/(1+θ))
def momentCurveMean (f θ : ℝ) := meanSize (momentCutoff f θ) θ

lemma moment_bound_positive (f : ℝ) (hf : 0<f) (hf1 : f<1) : 0< momentShapeBound f :=
  div_pos hf (sub_pos.mpr hf1)

lemma moment_base_positive (f θ : ℝ) (hf1 : f<1) (hθ : θ< momentShapeBound f) :
    0< momentBase f θ := by
  have := (lt_div_iff₀ (sub_pos.mpr hf1)).mp hθ
  unfold momentBase
  nlinarith

lemma moment_cutoff_valid (f θ : ℝ) (hf : 0<f) (hf1 : f<1)
    (hθ : 0<θ) (hs : θ< momentShapeBound f) :
    0< momentCutoff f θ ∧ momentCutoff f θ<1 := by
  have hq := moment_base_positive f θ hf1 hs
  have q1 : momentBase f θ<1 := by unfold momentBase; nlinarith
  exact ⟨Real.rpow_pos_of_pos hq _,Real.rpow_lt_one hq.le q1 (by positivity)⟩

lemma moment_cutoff_power (f θ : ℝ) (hf1 : f<1) (hθ : 0≤θ)
    (hs : θ< momentShapeBound f) :
    (momentCutoff f θ)^(θ+1)=momentBase f θ := by
  unfold momentCutoff
  rw [show 1/(1+θ)=(θ+1)⁻¹ by ring,Real.rpow_inv_rpow
    (moment_base_positive f θ hf1 hs).le (by linarith : θ+1≠0)]

lemma moment_cutoff_singleton (f θ : ℝ) (hf1 : f<1) (hθ : 0≤θ)
    (hs : θ< momentShapeBound f) : singleton (momentCutoff f θ) θ=f := by
  unfold singleton
  rw [moment_cutoff_power f θ hf1 hθ hs]
  unfold momentBase
  field_simp <;> ring

lemma moment_representation (f a θ : ℝ) (hf1 : f<1) (ha : 0<a) (hθ : 0<θ)
    (hf : singleton a θ=f) :
    θ< momentShapeBound f ∧ a=momentCutoff f θ := by
  have eq : a^(θ+1)=momentBase f θ := by
    unfold singleton at hf
    have := (div_eq_iff (by linarith : 1+θ≠0)).mp hf
    unfold momentBase
    linarith
  have hq : 0< momentBase f θ := by rw [← eq]; exact Real.rpow_pos_of_pos ha _
  have hs : θ< momentShapeBound f := by
    apply (lt_div_iff₀ (sub_pos.mpr hf1)).mpr
    unfold momentBase at hq
    nlinarith
  refine ⟨hs,?_⟩
  unfold momentCutoff
  rw [← eq,show 1/(1+θ)=(θ+1)⁻¹ by ring,Real.rpow_rpow_inv ha.le (by linarith : θ+1≠0)]

lemma moment_cutoff_continuousAt (f θ : ℝ) (hf1 : f<1) (hθ : 0≤θ)
    (hs : θ< momentShapeBound f) : ContinuousAt (momentCutoff f) θ := by
  have base : ContinuousAt (momentBase f) θ := by unfold momentBase; fun_prop
  have exponent : ContinuousAt (fun x : ℝ => 1/(1+x)) θ := by fun_prop (disch := linarith)
  exact base.rpow exponent (Or.inl (moment_base_positive f θ hf1 hs).ne')

lemma moment_cutoff_gradient (f θ : ℝ) (hf1 : f<1) (hθ : 0≤θ)
    (hs : θ< momentShapeBound f) :
    HasDerivAt (momentCutoff f)
      (-(1-f)*(1/(1+θ))*(momentBase f θ)^(1/(1+θ)-1)+
        (-1/(1+θ)^2)*(momentBase f θ)^(1/(1+θ))*Real.log (momentBase f θ)) θ := by
  have base : HasDerivAt (momentBase f) (-(1-f)) θ := by
    change HasDerivAt (fun x => f-(1-f)*x) (-(1-f)) θ
    simpa only [zero_sub,mul_one,Pi.sub_def,Pi.mul_def,id_eq] using
      (hasDerivAt_const θ f).sub ((hasDerivAt_id θ).const_mul (1-f))
  have exponent : HasDerivAt (fun x : ℝ => 1/(1+x)) (-1/(1+θ)^2) θ := by
    simpa only [one_div,Pi.inv_def,id_eq] using
      ((hasDerivAt_id θ).const_add 1).inv (by linarith : 1+θ≠0)
  exact base.rpow exponent (moment_base_positive f θ hf1 hs)

end YuleFit
