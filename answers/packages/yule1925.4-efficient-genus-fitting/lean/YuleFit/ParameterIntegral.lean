module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open MeasureTheory Filter

lemma parameter_integral_derivative (a b x₀ : ℝ) (hab : a≤b) (F G : ℝ → ℝ → ℝ)
    (hF : ∀ x, ContinuousOn (F x) (Set.Icc a b))
    (hG : ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2)
      (Set.Icc (x₀-1) (x₀+1) ×ˢ Set.Icc a b))
    (hderiv : ∀ u ∈ Set.Icc a b, ∀ x ∈ Set.Ioo (x₀-1) (x₀+1), HasDerivAt (fun z => F z u) (G x u) x) :
    HasDerivAt (fun x => ∫ u in a..b,F x u) (∫ u in a..b,G x₀ u) x₀ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have meas (x : ℝ) : AEStronglyMeasurable (F x) (volume.restrict (Set.Ioc a b)) :=
    ((hF x).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have contG : ContinuousOn (G x₀) (Set.Icc a b) := by
    have cont := hG.comp (show ContinuousOn (fun u : ℝ => (x₀,u)) (Set.Icc a b) from
      continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨⟨by linarith,by linarith⟩,hu⟩)
    exact cont
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume.restrict (Set.Ioc a b))
    (bound := fun _ => C) (s := Set.Ioo (x₀-1) (x₀+1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall meas)
    ((hF x₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((contG.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro x hx
      exact hC (x,u) ⟨⟨hx.1.le,hx.2.le⟩,hu.1.le,hu.2⟩)
    (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro x hx
      exact hderiv u ⟨hu.1.le,hu.2⟩ x hx)
  simpa only [intervalIntegral.integral_of_le hab] using result.2

end YuleFit
