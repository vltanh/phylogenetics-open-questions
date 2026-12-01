module
public import YuleFit.MeanSmooth
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open MeasureTheory Filter

/-- Joint smoothness justified by the compact fixed-interval representation of the actual mean. -/
lemma mean_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => meanSize q.1 q.2) (a,θ) := by
  let U : Set (ℝ × ℝ) := Set.Ioo (0:ℝ) 1 ×ˢ Set.univ
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q z => ((1-q.1)*z+q.1)^(q.2-2)
  have kernel : ContDiffOn ℝ n F.uncurry (U ×ˢ Set.Icc (0:ℝ) 1) := by
    apply ContDiffOn.rpow (by fun_prop) (by fun_prop)
    intro q hq
    change (1-q.1.1)*q.2+q.1.1≠0
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_pos.mpr hq.1.1.2).le hq.2.1) hq.1.1.1).ne'
  have un : U ∈ nhds (a,θ) := prod_mem_nhds (Ioo_mem_nhds ha hb) univ_mem
  have openU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have smooth := ContDiffOn.parametric_integral (f := F) (μ := volume)
    (s₀ := Set.Ioc (0:ℝ) 1) openU isCompact_Icc Set.Ioc_subset_Icc_self kernel (by simp)
  have di : ContDiffAt ℝ n (fun q : ℝ × ℝ => ∫ z : ℝ in 0..1,F q z) (a,θ) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      (smooth (a,θ) (mem_of_mem_nhds un)).contDiffAt un
  have lhs : ContDiffAt ℝ n (fun q : ℝ × ℝ => 1+(1-q.1)*(∫ z : ℝ in 0..1,F q z)) (a,θ) := by
    fun_prop
  apply lhs.congr_of_eventuallyEq
  filter_upwards [un] with q hq
  exact mean_fixed_interval q.1 q.2 hq.1.1 hq.1.2

def momentMap (q : ℝ × ℝ) : ℝ × ℝ := (singleton q.1 q.2,meanSize q.1 q.2)

lemma moment_map_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ContDiffAt ℝ n momentMap (a,θ) := by
  have sing : ContDiffAt ℝ n (fun q : ℝ × ℝ => singleton q.1 q.2) (a,θ) := by
    unfold singleton
    fun_prop (disch := positivity)
  exact sing.prodMk (mean_joint_contDiffAt n a θ ha hb)

end YuleFit
