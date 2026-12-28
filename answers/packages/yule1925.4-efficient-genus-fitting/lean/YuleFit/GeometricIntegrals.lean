module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval
open MeasureTheory Filter

lemma geometric_succ (r : ℝ) (h0 : 0≤r) (h1 : r<1) :
    HasSum (fun k : ℕ => (k+1:ℝ)*r^k) (1/(1-r)^2) := by
  have hr : ‖r‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hz : 1-r≠0 := (sub_pos.mpr h1).ne'
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one h0 h1) using 1
  · ext k
    ring
  · field_simp
    ring

lemma geometric_integrals (a : ℝ) (ha : 0<a) (hb : a<1) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a 1)) :
    HasSum (fun k : ℕ => ∫ u in a..1, f u*(1-u)^k) (∫ u in a..1, f u/u) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0≤C := (norm_nonneg (f a)).trans (hC a ⟨le_rfl,hb.le⟩)
  have hg := (hasSum_geometric_of_lt_one (sub_pos.mpr hb).le (by linarith : 1-a<1)).summable
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => C*(1-a)^k)
  · intro k
    have cont : ContinuousOn (fun u : ℝ => f u*(1-u)^k) (Set.Icc a 1) :=
      hf.mul ((continuousOn_const.sub continuousOn_id).pow k)
    simpa only [Set.uIoc_of_le hb.le] using
      (cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro k
    exact Eventually.of_forall fun u hu => by
      rw [Set.uIoc_of_le hb.le] at hu
      have hbase : 0≤1-u := sub_nonneg.mpr hu.2
      simp only [norm_mul,norm_pow,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      gcongr <;> first | positivity | exact hC u ⟨hu.1.le,hu.2⟩ | linarith [hu.1,hu.2]
  · exact Eventually.of_forall fun _ _ => hg.mul_left C
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u hu => by
      rw [Set.uIoc_of_le hb.le] at hu
      have hbase : 0≤1-u := sub_nonneg.mpr hu.2
      have sum := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hu.2)
        (by linarith [hu.1,ha] : 1-u<1)).mul_left (f u)
      simpa only [sub_sub_cancel,div_eq_mul_inv] using sum

lemma geometric_moment_integrals (a : ℝ) (ha : 0<a) (hb : a<1) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a 1)) :
    HasSum (fun k : ℕ => ∫ u in a..1, (k+1:ℝ)*f u*(1-u)^k)
      (∫ u in a..1, f u/u^2) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0≤C := (norm_nonneg (f a)).trans (hC a ⟨le_rfl,hb.le⟩)
  have hg := (geometric_succ (1-a) (sub_pos.mpr hb).le (by linarith)).summable
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (k : ℕ) (_ : ℝ) => C*((k+1:ℝ)*(1-a)^k))
  · intro k
    have cont : ContinuousOn (fun u : ℝ => (k+1:ℝ)*f u*(1-u)^k) (Set.Icc a 1) :=
      (continuousOn_const.mul hf).mul ((continuousOn_const.sub continuousOn_id).pow k)
    simpa only [Set.uIoc_of_le hb.le] using
      (cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro k
    exact Eventually.of_forall fun u hu => by
      rw [Set.uIoc_of_le hb.le] at hu
      have hbase : 0≤1-u := sub_nonneg.mpr hu.2
      simp only [norm_mul,norm_pow,Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
        Real.norm_of_nonneg (by positivity : 0≤(k+1:ℝ))]
      calc (k+1:ℝ)*‖f u‖*(1-u)^k ≤ (k+1:ℝ)*C*(1-a)^k := by
             gcongr <;> first | positivity | exact hC u ⟨hu.1.le,hu.2⟩ | linarith [hu.1,hu.2]
           _ = C*((k+1:ℝ)*(1-a)^k) := by ring
  · exact Eventually.of_forall fun _ _ => hg.mul_left C
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u hu => by
      rw [Set.uIoc_of_le hb.le] at hu
      have hbase : 0≤1-u := sub_nonneg.mpr hu.2
      have sum := (geometric_succ (1-u) (sub_nonneg.mpr hu.2)
        (by linarith [hu.1,ha])).mul_left (f u)
      convert sum using 1
      · ext k
        ring
      · simp only [sub_sub_cancel]
        ring

lemma continuous_rpow_on (a θ : ℝ) (ha : 0<a) :
    ContinuousOn (fun u : ℝ => u^θ) (Set.Icc a 1) := by
  apply continuousOn_of_forall_continuousAt
  intro u hu
  exact continuousAt_id.rpow_const (Or.inl (ha.trans_le hu.1).ne')

end YuleFit
