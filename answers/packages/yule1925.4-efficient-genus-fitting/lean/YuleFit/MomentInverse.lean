module
public import YuleFit.MomentSmooth
public import YuleFit.MomentCurveMonotone
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma moment_map_derivative_axes (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (fderiv ℝ momentMap (a,θ)) (1,0)=(a^θ,-a^θ/a^2) ∧
    (fderiv ℝ momentMap (a,θ)) (0,1)=
      ((∫ u in a..1,weight θ u),(∫ u in a..1,u^(θ-2)*Real.log u)) := by
  have d := (moment_map_contDiffAt 1 a θ ha hb hθ).differentiableAt_one.hasFDerivAt
  constructor
  · have path := d.comp_hasDerivAt (f := fun x => (x,θ)) a
      (by simpa only [id_eq] using (hasDerivAt_id a).prodMk (hasDerivAt_const a θ))
    have actual := (singleton_cutoff_gradient a θ ha hb hθ).prodMk (mean_cutoff_gradient a θ ha hb)
    change HasDerivAt (fun x => momentMap (x,θ)) (a^θ,-a^θ/a^2) a at actual
    simpa only [Function.comp_def] using path.unique actual
  · have path := d.comp_hasDerivAt (f := fun x => (a,x)) θ
      (by simpa only [id_eq] using (hasDerivAt_const θ a).prodMk (hasDerivAt_id θ))
    have actual := (singleton_shape_gradient a θ ha hb hθ).prodMk (mean_shape_gradient a θ ha hb)
    change HasDerivAt (fun x => momentMap (a,x)) _ θ at actual
    simpa only [Function.comp_def] using path.unique actual

lemma moment_map_derivative_apply (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (u : ℝ × ℝ) :
    (fderiv ℝ momentMap (a,θ)) u=
      (a^θ*u.1+(∫ z in a..1,weight θ z)*u.2,
        (-a^θ/a^2)*u.1+(∫ z in a..1,z^(θ-2)*Real.log z)*u.2) := by
  have axes := moment_map_derivative_axes a θ ha hb hθ
  have decomp : u=u.1 • ((1:ℝ),0)+u.2 • ((0:ℝ),1) := by ext <;> simp
  conv_lhs => rw [decomp,map_add,map_smul,map_smul,axes.1,axes.2]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma moment_map_derivative_injective (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Function.Injective (fderiv ℝ momentMap (a,θ)) := by
  intro v w heq
  have zero : (fderiv ℝ momentMap (a,θ)) (v-w)=0 := by rw [map_sub,heq,sub_self]
  rw [moment_map_derivative_apply a θ ha hb hθ] at zero
  have e1 := congrArg Prod.fst zero
  have e2 := congrArg Prod.snd zero
  change a^θ*(v.1-w.1)+(∫ z in a..1,weight θ z)*(v.2-w.2)=0 at e1
  change (-a^θ/a^2)*(v.1-w.1)+(∫ z in a..1,z^(θ-2)*Real.log z)*(v.2-w.2)=0 at e2
  have det : 0<a^θ*(∫ z in a..1,z^(θ-2)*Real.log z)-
      (∫ z in a..1,weight θ z)*(-a^θ/a^2) := by
    have positive := mean_jac_positive_core a θ ha hb
    rw [← moment_jacobian_det a θ ha hb,originalMomentJacobian,Matrix.det_fin_two_of] at positive
    exact positive
  have eliminated : (a^θ*(∫ z in a..1,z^(θ-2)*Real.log z)-
      (∫ z in a..1,weight θ z)*(-a^θ/a^2))*(v.2-w.2)=0 := by
    linear_combination a^θ*e2-(-a^θ/a^2)*e1
  have hy : v.2-w.2=0 := (mul_eq_zero.mp eliminated).resolve_left det.ne'
  have hx : v.1-w.1=0 := by
    rw [hy,mul_zero,add_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_left (Real.rpow_pos_of_pos ha θ).ne'
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

/-- The paper's smooth local moment inverse and its quantitative local bound, constructed by IFT. -/
lemma exists_local_moment_inverse (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ∃ (g : (ℝ × ℝ) → ℝ × ℝ) (C : ℝ),0<C ∧ g (momentMap (a,θ))=(a,θ) ∧ ContinuousAt g (momentMap (a,θ)) ∧
      ∀ᶠ y in nhds (momentMap (a,θ)),momentMap (g y)=y ∧
        (0<(g y).1 ∧ (g y).1<1 ∧ 0<(g y).2) ∧
        ‖g y-(a,θ)‖≤C*‖y-momentMap (a,θ)‖ := by
  let L := fderiv ℝ momentMap (a,θ)
  have hinj : Function.Injective L := moment_map_derivative_injective a θ ha hb hθ
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have de : HasFDerivAt momentMap (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a,θ) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (moment_map_contDiffAt 1 a θ ha hb hθ).differentiableAt_one.hasFDerivAt
  have strict := (moment_map_contDiffAt 1 a θ ha hb hθ).hasStrictFDerivAt de (by norm_num)
  let g := strict.localInverse momentMap e (a,θ)
  have image : g (momentMap (a,θ))=(a,θ) := strict.localInverse_apply_image
  have right : ∀ᶠ y in nhds (momentMap (a,θ)),momentMap (g y)=y := strict.eventually_right_inverse
  have valid : ∀ᶠ y in nhds (momentMap (a,θ)),g y ∈ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ) :=
    strict.localInverse_tendsto (prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ))
  obtain ⟨C,bound⟩ := Asymptotics.isBigO_iff.mp strict.to_localInverse.hasFDerivAt.isBigO_sub
  refine ⟨g,|C|+1,by positivity,image,strict.localInverse_continuousAt,?_⟩
  filter_upwards [right,valid,bound] with y hy hv hbound
  refine ⟨hy,⟨hv.1.1,hv.1.2,hv.2⟩,?_⟩
  change ‖g y-g (momentMap (a,θ))‖≤C*‖y-momentMap (a,θ)‖ at hbound
  rw [image] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _))

end YuleFit
