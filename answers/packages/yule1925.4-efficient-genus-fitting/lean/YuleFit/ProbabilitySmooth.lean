module
public import YuleFit.Moments
public import YuleFit.Derivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open MeasureTheory Filter

lemma probability_fixed_interval (a θ : ℝ) (k : ℕ) :
    prob a θ k=a^(θ+1)*(1-a)^k+
      θ*((1-a)*(∫ z : ℝ in 0..1,((1-a)*z+a)^θ*(1-((1-a)*z+a))^k)) := by
  unfold prob
  have sub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun u : ℝ => u^θ*(1-u)^k) (a := 0) (b := 1) (1-a) a
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at sub
  rw [sub]

/-- The original probability law is jointly smooth on the genuine finite-age parameter domain. -/
lemma probability_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => prob q.1 q.2 k) (a,θ) := by
  let U : Set (ℝ × ℝ) := Set.Ioo (0:ℝ) 1 ×ˢ Set.univ
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q z =>
    ((1-q.1)*z+q.1)^q.2*(1-((1-q.1)*z+q.1))^k
  have kernel : ContDiffOn ℝ n F.uncurry (U ×ˢ Set.Icc (0:ℝ) 1) := by
    apply ContDiffOn.mul
    · apply ContDiffOn.rpow (by fun_prop) (by fun_prop)
      intro q hq
      change (1-q.1.1)*q.2+q.1.1≠0
      exact (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_pos.mpr hq.1.1.2).le hq.2.1) hq.1.1.1).ne'
    · fun_prop
  have un : U ∈ nhds (a,θ) := prod_mem_nhds (Ioo_mem_nhds ha hb) univ_mem
  have smooth := ContDiffOn.parametric_integral (f := F) (μ := volume)
    (s₀ := Set.Ioc (0:ℝ) 1) (isOpen_Ioo.prod isOpen_univ) isCompact_Icc
    Set.Ioc_subset_Icc_self kernel (by simp)
  have di : ContDiffAt ℝ n (fun q : ℝ × ℝ => ∫ z : ℝ in 0..1,F q z) (a,θ) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      (smooth (a,θ) (mem_of_mem_nhds un)).contDiffAt un
  have expression : ContDiffAt ℝ n (fun q : ℝ × ℝ => q.1^(q.2+1)*(1-q.1)^k+
      q.2*((1-q.1)*(∫ z : ℝ in 0..1,F q z))) (a,θ) := by
    have atom : ContDiffAt ℝ n (fun q : ℝ × ℝ => q.1^(q.2+1)) (a,θ) :=
      ContDiffAt.rpow (by fun_prop) (by fun_prop) ha.ne'
    fun_prop
  apply expression.congr_of_eventuallyEq
  exact Eventually.of_forall fun q => probability_fixed_interval q.1 q.2 k

end YuleFit
