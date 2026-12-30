module

public import LocusQuartets.GrowthEvent
public import LocusQuartets.Species
public import LocusQuartets.Joint

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Six

open Filter Topology MeasureTheory Species
open scoped Classical

variable {p : Rates} {agg : Bool} {B T : Six.Tree} {g j : Curve} {u : ℝ}

/-- Evaluate the exact finite-time transition on s = u t². No assertion
about the sign at equality of the leading coefficients is needed. -/
theorem pure_quadratic (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) (hu : 0 < u) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon),
    Experiment p agg g j B T t (u*t^2) μ W →
      (u < p.threshold agg → Selects μ W (fun U => U = T)) ∧
      (p.threshold agg < u → Selects μ W (fun U => U = B)) := by
  obtain ⟨q,hq,hphase⟩ := exact_transition hp hb ht hg hj
  have hs : Leading 2 (fun t => u*t^2) u := by simpa using (Leading.power 2).cmul u
  have he := (Leading.time.sub (hs.lower (k:=1) (by decide))).eventually_pos (by norm_num)
  have lo : ∀ᶠ t in 𝓝[>] 0, u < p.threshold agg → u*t^2 < q t := by
    by_cases h : u < p.threshold agg
    · exact ((hq.sub hs).eventually_pos (sub_pos.mpr h)).mono fun _ hy _ => sub_pos.mp hy
    exact Eventually.of_forall fun _ h' => (h h').elim
  have hi : ∀ᶠ t in 𝓝[>] 0, p.threshold agg < u → q t < u*t^2 := by
    by_cases h : p.threshold agg < u
    · exact ((hs.sub hq).eventually_pos (sub_pos.mpr h)).mono fun _ hy _ => sub_pos.mp hy
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hphase,he,lo,hi,time_pos] with t h hy hl hr hpos
  intro Ω _ μ _ W he
  have hh := h.2 (u*t^2) (by positivity) (sub_pos.mp hy).le Ω μ W he
  exact ⟨fun h => hh.1 (hl h),fun h => hh.2.1 (hr h)⟩

/-- The minimum internal length on the shifted family has positive
quadratic coefficient 2u, measured relative to physical height. -/
theorem length_ratio (p : Rates) :
    Tendsto (fun t => min t (2*p.upper t) / p.height t ^ 2)
      (𝓝[>] 0) (𝓝 (2*p.u)) := by
  have he := (Leading.time.sub ((p.upper_leading.cmul 2).lower (k:=1) (by decide))).eventually_pos
    (by norm_num)
  have hl := p.upper_leading.cmul 2
  have hh := p.height_leading
  unfold Leading at hl hh
  have h := hl.div (hh.pow 2) (by norm_num)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [he,time_pos] with t ht hpos
  rw [min_eq_right (sub_pos.mp ht).le,Pi.div_apply,pow_one,div_pow]
  field_simp

theorem defeats_smaller (hp : 0 < p.u) {ρ : ℝ → ℝ} (hρ : Leading 2 ρ 0) :
    ∀ᶠ t in 𝓝[>] 0, ρ (p.height t) < min t (2 * p.upper t) := by
  have hh : Tendsto p.height (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Leading.at_zero.mp (p.height_leading.lower (by decide)),time_pos.mono fun _ ht =>
        p.height_pos ht⟩
  unfold Leading at hρ
  have he := (length_ratio p).sub (hρ.comp hh)
  filter_upwards [time_pos,(tendsto_order.mp he).1 0 (by linarith)] with t ht hv
  have hp := p.height_pos ht
  exact (div_lt_div_iff_of_pos_right (pow_pos hp 2)).mp (sub_pos.mp hv)

/-- Any o(H²) minimum-edge requirement holds on a sufficiently short
member of this family. Both scoring rules then choose the false split.
Nonempty joint samples witness the claim in the projected experiment. -/
theorem sharp_order (hu : 0 < p.u) (hl : p.u < p.threshold true)
    {ρ : ℝ → ℝ} (hρ : Leading 2 ρ 0) :
    ∃ B T : Six.Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      ∀ᶠ t in 𝓝[>] 0, ∃ ht : 0 < t,
        let D := Layout.atRates p ht
        D.full.topology = B ∧
        (∀ x ∈ D.tree.internal Population.duration, ρ (p.height t) < x) ∧
        ∀ agg, (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ) (W : ℕ → Ω → Weights Taxon),
            p.Observations agg pairs B t μ W) ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (W : ℕ → Ω → Weights Taxon),
            p.Observations agg pairs B t μ W → Selects μ W (fun U => U = T) := by
  obtain ⟨B,T,hb,ht⟩ := exists_trees
  refine ⟨B,T,hb,ht,distinct_trees hb ht,?_⟩
  have low (r : Bool) : Predicts p r B T := by
    apply threshold_low _ _ ht
    cases r
    · exact hl.trans p.threshold_order
    · exact hl
  filter_upwards [time_pos,defeats_smaller hu hρ,low true,low false] with t hpos hmin h₁ h₂
  refine ⟨hpos,(Layout.atRates p hpos).topology_eq hb,?_,fun r => ⟨?_,?_⟩⟩
  · intro x hx
    rw [Layout.atRates_internal p hpos,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hmin.trans_le (min_le_left _ _)
    · exact hmin.trans_le (min_le_right _ _)
  · obtain ⟨Ω,S,μ,I,W,h,_⟩ := Coupling.realization p r t hpos hb
    exact ⟨Ω,S,μ,I,W,h⟩
  · cases r
    · exact h₂
    · exact h₁

end LocusQuartets.Six
