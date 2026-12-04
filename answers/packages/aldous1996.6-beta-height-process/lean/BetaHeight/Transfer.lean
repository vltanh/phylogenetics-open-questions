module
public import BetaHeight.Defs

public noncomputable section
namespace BetaHeight
open Filter MeasureTheory
open scoped Topology

/-- The two leaf coordinates represent precisely the same knot. -/
theorem same_knot (n i : ℕ) (hn : 0<n) (hi : i≤n) :
    (n : ℝ) * ((i:ℝ)/n)/(n+1) = (i:ℝ)/(n+1) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [h]

/-- Thus the two piecewise-linear interpolants agree on every corresponding segment. -/
theorem same_cell (n i : ℕ) (a b t : ℝ) :
    cell (n+1) i a b ((n:ℝ)*t/(n+1)) = cell n i a b t := by
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  simp only [cell, Nat.cast_add, Nat.cast_one]
  field_simp [h]
  <;> ring

theorem mesh_error (n : ℕ) : dist (clock n) (ContinuousMap.id Interval) ≤ 1/((n:ℝ)+1) := by
  apply (ContinuousMap.dist_le (by positivity)).2
  intro t
  change |(n:ℝ) * t.val / (n+1) - t.val| ≤ _
  have diff : (n:ℝ) * t.val / (n+1) - t.val = -(t.val / (n+1)) := by
    field_simp
    <;> ring
  rw [diff, abs_neg, abs_of_nonneg (div_nonneg t.2.1 (by positivity))]
  exact div_le_div_of_nonneg_right t.2.2 (by positivity)

theorem mesh_tends : Tendsto clock atTop (𝓝 (ContinuousMap.id Interval)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) mesh_error tendsto_one_div_add_atTop_nhds_zero_nat

/-- This is the transfer of Corollary 16 to the original problem's grid.
The published stochastic limit on the padded grid is an explicit input. -/
theorem original_grid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (B n) μ)
    (published : TendstoInMeasure μ B atTop H) :
    TendstoInMeasure μ (fun n ω => (B n ω).comp (clock n)) atTop H := by
  have hm' (n : ℕ) : AEStronglyMeasurable (fun ω => (B n ω).comp (clock n)) μ := by
    have hcont : Continuous (fun f : Curve => f.comp (clock n)) :=
      ContinuousMap.continuous_comp'.comp (continuous_const.prodMk continuous_id)
    exact hcont.comp_aestronglyMeasurable (hm n)
  apply (exists_seq_tendstoInMeasure_atTop_iff hm').2
  intro s hs
  obtain ⟨r,hr,hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hm).1 published s hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hae] with ω hω
  have ht := mesh_tends.comp (hs.tendsto_atTop.comp hr.tendsto_atTop)
  simpa [Function.comp_def] using hω.compCM ht

/-- Any continuous observable of the height path transfers jointly by choosing a product target.
This includes externally specified continuous functions on the limiting excursion. -/
theorem observables {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ)
    (h : TendstoInMeasure μ A atTop H) (F : Curve → E) (hF : Continuous F) :
    TendstoInMeasure μ (fun n ω => F (A n ω)) atTop (fun ω => F (H ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => hF.comp_aestronglyMeasurable (hm n))).2
  intro s hs
  obtain ⟨r,hr,hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hm).1 h s hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hae] with ω hω
  exact (hF.tendsto (H ω)).comp hω

/-- Apply the grid transfer with the precise vertical scale of Corollary 16. -/
theorem aldous_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (β : ℝ) (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => scaled β n (B n ω)) μ)
    (published : TendstoInMeasure μ (fun n ω => scaled β n (B n ω)) atTop H) :
    TendstoInMeasure μ (fun n ω => scaled β n ((B n ω).comp (clock n))) atTop H := by
  have eqn (n : ℕ) (ω : Ω) :
      scaled β n ((B n ω).comp (clock n)) = (scaled β n (B n ω)).comp (clock n) := by
    ext x
    rfl
  simpa only [eqn] using original_grid μ (fun n ω => scaled β n (B n ω)) H hm published

set_option maxHeartbeats 1000000 in
/-- Uniform perturbations that vanish deterministically preserve the distributional conclusion. -/
theorem small_perturbation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A D : ℕ → Ω → Curve) (H : Ω → Curve) (η : ℕ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ) (hd : ∀ n, AEStronglyMeasurable (D n) μ)
    (hη : Tendsto η atTop (𝓝 0)) (near : ∀ n ω, dist (D n ω) (A n ω) ≤ η n)
    (ha : TendstoInMeasure μ A atTop H) : TendstoInMeasure μ D atTop H := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hd).2
  intro s hs
  obtain ⟨r,hr,hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hm).1 ha s hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hae] with ω hω
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := (hη.comp (hs.tendsto_atTop.comp hr.tendsto_atTop)).add
    (tendsto_iff_dist_tendsto_zero.mp hω)
  apply squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (A (s (r k)) ω) _).trans
    (add_le_add_left (near (s (r k)) ω) _))
  simpa only [Function.comp_def, zero_add] using lim

end BetaHeight
