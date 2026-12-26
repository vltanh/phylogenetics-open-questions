module

public import OptimalQuartetRates.Compact
public import OptimalQuartetRates.Short
public import OptimalQuartetRates.Convex

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Filter Set
open scoped Topology

theorem finite_edge_optima_converge (τ rStar : ℝ) (hτ : 0 < τ)
    (hstar : Maximizes (coefficient τ) rStar)
    (best : ℝ → ℝ)
    (hbest : ∀ f, 0 < f → Maximizes (fun r => exponent r τ f) (best f)) :
    Tendsto best (nhdsWithin 0 (Set.Ioi 0)) (nhds rStar) := by
  have hs := coefficient_pos τ rStar hstar.1
  obtain ⟨a, z, ha, bound⟩ := rateInterval τ 1 (coefficient τ rStar/2) hτ (by positivity)
  have pos : ∀ᶠ f : ℝ in 𝓝[>] 0, 0 < f := self_mem_nhdsWithin
  have below : ∀ᶠ f : ℝ in 𝓝[>] 0, f < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have close : ∀ᶠ f : ℝ in 𝓝[>] 0, coefficient τ rStar/2 < exponent rStar τ f / f^2 := (short_edge_limit rStar τ hstar.1 hτ).eventually
    (eventually_gt_nhds (show coefficient τ rStar/2 < coefficient τ rStar by linarith))
  have inside : ∀ᶠ f : ℝ in 𝓝[>] 0, best f ∈ Icc a z := by
    filter_upwards [pos, below, close] with f hf hb he
    exact bound _ _ (hbest f hf).1 hf hb.le ((le_of_lt he).trans
      (div_le_div_of_nonneg_right ((hbest f hf).2 rStar hstar.1) (sq_nonneg f)))
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt inside
  intro x hx cluster
  obtain ⟨U, hu, tx⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  have hp := ha.trans_le hx.1
  have tid : Tendsto id (U : Filter ℝ) (𝓝[>] 0) := tendsto_id.mono_left hu
  have goal : Maximizes (coefficient τ) x := by
    refine ⟨hp, fun s h => ?_⟩
    apply le_of_tendsto_of_tendsto ((short_edge_limit s τ h hτ).mono_left hu)
      (joint_short (U : Filter ℝ) best id x τ hp hτ tx tid)
    filter_upwards [pos.filter_mono hu] with f hf
    exact div_le_div_of_nonneg_right ((hbest f hf).2 s h) (sq_nonneg f)
  exact (unique_short_edge_optimum τ hτ).2.unique goal hstar

end OptimalQuartetRates
