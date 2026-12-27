module
public import YuleFit.MomentIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open MeasureTheory Filter

lemma mean_fixed_interval (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    meanSize a θ=1+(1-a)*(∫ z : ℝ in 0..1,((1-a)*z+a)^(θ-2)) := by
  rw [mean_integral a θ ha hb]
  have sub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun u : ℝ => u^(θ-2)) (a := 0) (b := 1) (1-a) a
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at sub
  rw [sub]

/-- Smoothness of the actual mean, including the removable logarithmic case at shape one. -/
lemma mean_joint_differentiableAt (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => meanSize q.1 q.2) (a,θ) := by
  let U : Set (ℝ × ℝ) := Set.Ioo (0:ℝ) 1 ×ˢ Set.univ
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q z => ((1-q.1)*z+q.1)^(q.2-2)
  have kernel : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Set.Icc (0:ℝ) 1) := by
    apply ContDiffOn.rpow (by fun_prop)
      (by fun_prop)
    intro q hq
    change (1-q.1.1)*q.2+q.1.1≠0
    have hp : 0<q.1.1 := hq.1.1.1
    have hq1 : q.1.1<1 := hq.1.1.2
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hq1).le hq.2.1) hp).ne'
  have un : U ∈ nhds (a,θ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Ioo_mem_nhds ha hb) univ_mem
  have d := hasFDerivAt_integral_of_contDiffOn (f := F) (μ := volume) (s := Set.Ioc (0:ℝ) 1)
    un isCompact_Icc (by simp) Set.Ioc_subset_Icc_self kernel
  have di : DifferentiableAt ℝ (fun q : ℝ × ℝ => ∫ z : ℝ in 0..1,F q z) (a,θ) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using d.differentiableAt
  have lhs : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1+(1-q.1)*(∫ z : ℝ in 0..1,F q z)) (a,θ) := by
    fun_prop
  apply lhs.congr_of_eventuallyEq
  filter_upwards [un] with q hq
  exact mean_fixed_interval q.1 q.2 hq.1.1 hq.1.2

/-- The ordinary two-variable chain rule with each component derivative explicitly identified. -/
lemma scalar_path_gradient (F : ℝ × ℝ → ℝ) (a θ dA fa ft : ℝ)
    (hF : DifferentiableAt ℝ F (a,θ))
    (hfa : HasDerivAt (fun x => F (x,θ)) fa a)
    (hft : HasDerivAt (fun x => F (a,x)) ft θ)
    (A : ℝ → ℝ) (value : A θ=a) (derivA : HasDerivAt A dA θ) :
    HasDerivAt (fun x => F (A x,x)) (fa*dA+ft) θ := by
  let L := fderiv ℝ F (a,θ)
  have d : HasFDerivAt F L (a,θ) := hF.hasFDerivAt
  have da : HasDerivAt (fun x => F (x,θ)) (L (1,0)) a := by
    simpa only [Function.comp_def,id_eq] using
      d.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a θ))
  have dt : HasDerivAt (fun x => F (a,x)) (L (0,1)) θ := by
    simpa only [Function.comp_def,id_eq] using
      d.comp_hasDerivAt θ ((hasDerivAt_const θ a).prodMk (hasDerivAt_id θ))
  have va := da.unique hfa
  have vt := dt.unique hft
  have dpath : HasFDerivAt F L (A θ,θ) := by rw [value]; exact d
  have path := dpath.comp_hasDerivAt (f := fun x => (A x,x)) θ
    (by simpa only [id_eq] using derivA.prodMk (hasDerivAt_id θ))
  rw [show (dA,(1:ℝ))=dA • ((1:ℝ),0)+((0:ℝ),1) by ext <;> simp] at path
  rw [map_add,map_smul,va,vt] at path
  simpa only [Function.comp_def,smul_eq_mul,mul_comm] using path

/-- The chain rule along the paper's fixed-singleton curve, including shape one. -/
lemma mean_path_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (A : ℝ → ℝ) (dA : ℝ)
    (value : A θ=a) (derivA : HasDerivAt A dA θ) :
    HasDerivAt (fun x => meanSize (A x) x)
      ((-a^θ/a^2)*dA+(∫ u in a..1,u^(θ-2)*Real.log u)) θ :=
  scalar_path_gradient (fun q => meanSize q.1 q.2) a θ dA _ _
    (mean_joint_differentiableAt a θ ha hb) (mean_cutoff_gradient a θ ha hb)
    (mean_shape_gradient a θ ha hb) A value derivA

lemma singleton_path_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (A : ℝ → ℝ) (dA : ℝ) (value : A θ=a) (derivA : HasDerivAt A dA θ) :
    HasDerivAt (fun x => singleton (A x) x)
      (a^θ*dA+(∫ u in a..1,weight θ u)) θ := by
  have smooth : DifferentiableAt ℝ (fun q : ℝ × ℝ => singleton q.1 q.2) (a,θ) := by
    unfold singleton
    fun_prop (disch := positivity)
  exact scalar_path_gradient (fun q => singleton q.1 q.2) a θ dA _ _ smooth
    (singleton_cutoff_gradient a θ ha hb hθ) (singleton_shape_gradient a θ ha hb hθ) A value derivA

end YuleFit
