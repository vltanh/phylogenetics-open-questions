module

public import CasterGTR.Failure
public import CasterGTR.Resolved
import CasterGTR.Sampling

/-! # Statistical characterization on the same family of species quartets -/

@[expose] public noncomputable section

open Filter Topology Finset MeasureTheory Phylogenetics
open scoped ENNReal
open CasterGTR.History

namespace CasterGTR

private theorem high_probability {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {s : ℕ → Set E} (hs : ∀ n, MeasurableSet (s n))
    (hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n) :
    Tendsto (fun n => μ (s n)) atTop (𝓝 1) := by
  let g (n : ℕ) := (s n).indicator (1 : E → ℝ≥0∞)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 1) := by
    filter_upwards [hev] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    exact (Set.indicator_of_mem hn (1 : E → ℝ≥0∞)).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => 1)
    (fun _ => 1) (fun n => measurable_one.indicator (hs n)) (fun n =>
      ae_of_all _ fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x)
    (by simp) ht
  simpa only [g, lintegral_indicator_one (hs _), lintegral_const, measure_univ, one_mul] using h

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {π : α → ℝ} {Q : Matrix α α ℝ}

/-- A comparison uses the same table at every positive age, outgroup,
and resolution. The index n gives a fixed width τ/(n+2). -/
def Wins (π : α → ℝ) (Q : Matrix α α ℝ) (v : Leaves → ℝ) (r : ℝ)
    (W : Pattern α → ℝ) : Prop :=
  ∀ b o τ T, 0 < τ → 0 < T → ∀ n, Tendsto (fun k =>
    columns π Q b o v r τ T n {g | 0 < ∑ i ∈ range k, oriented b (W (g i))}) atTop (𝓝 1)

private theorem iid_wins {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {V : E → ℝ} (hm : Measurable V) (hi : Integrable V μ) (hp : 0 < ∫ z, V z ∂μ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => μ)
      {z | 0 < ∑ i ∈ range k, V (z i)}) atTop (𝓝 1) := by
  have hs (k : ℕ) : MeasurableSet {z : ℕ → E | 0 < ∑ i ∈ range k, V (z i)} :=
    measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ => hm.comp (measurable_pi_apply i))
  refine high_probability hs ?_
  filter_upwards [iid_average hm hi] with z hz
  filter_upwards [hz.eventually (lt_mem_nhds hp)] with k hk
  exact lt_of_not_ge fun h => (not_lt_of_ge
    (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg k))) hk

theorem wins_of_modes (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) {a : ℝ} {f g : α → ℝ}
    (hf : Repeated.Mode Q a f) (hg : Repeated.Mode Q a g)
    (hi : Repeated.Visible Q f g) {v : Leaves → ℝ} {r : ℝ}
    (hv : ∀ i, 0 < v i) (hr : 0 < r) : Wins π Q v r (difference f g) := by
  intro b o τ T hτ hT n
  let V := fun z => oriented b (difference f g z)
  let G := sample b o v r τ T
  let μ := G.law law π Q n
  have hμ : IsProbabilityMeasure μ := G.law_probability law hπ hn hQ n
  have hm : Measurable V := measurable_of_finite _
  have hi' : Integrable V μ := Integrable.of_finite
  have hp : 0 < ∫ z, V z ∂μ := by
    have he : (∫ z, V z ∂μ) = oriented b (G.mean law (patternMean π Q (difference f g)) n) := by
      cases b
      · change (∫ z, -difference f g z ∂G.law law π Q n) = -_
        rw [integral_neg, G.law_integral law hπ hn hQ]
      · exact G.law_integral law hπ hn hQ _ _
    rw [he]
    exact resolved_gap hπ hn hQ hf hg hi b o hv hr hτ hT n
  exact iid_wins hm hi' hp

/-- Even if the rates are disclosed before choosing a table, universal
success on these comparisons is equivalent to a repeated eigenvalue. Paper `ext:single`. -/
theorem singles_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hc : Repeated.Connected Q) (hrev : IsReversible π Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    RepeatedRate Q ↔ ∀ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) →
      r ∈ Set.Ioo l u → ∃ W : Pattern α → ℝ, Wins π Q v r W := by
  constructor
  · rintro ⟨a,f,g,hf,hg,hi⟩ v r hv hr
    exact ⟨difference f g, wins_of_modes hπ hn hQ hf hg (Repeated.visible_of_independent hc hi)
      (fun i => hl.trans (hv i).1) (hl.trans hr.1)⟩
  intro h
  by_contra hsimple
  obtain ⟨v,r,hv,hr,hbad⟩ := simple_failure hπ hn hQ hrev hsimple hl hu
  obtain ⟨W,hw⟩ := h v r hv hr
  obtain ⟨b,o,τ,T,hτ,hT,hfail⟩ := hbad W
  obtain ⟨n,he⟩ := hfail.exists
  have hle : (1:ℝ≥0∞) ≤ 1/2 := (hw b o τ T hτ hT n).limsup_eq ▸ he.1
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)] at hle
  norm_num at hle

def VisibleRate (Q : Matrix α α ℝ) : Prop :=
  ∃ (r : ℝ) (f g : α → ℝ), Repeated.Mode Q r f ∧ Repeated.Mode Q r g ∧ Repeated.Visible Q f g

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem visibleRate_iff (hc : Repeated.Connected Q) : VisibleRate Q ↔ RepeatedRate Q := by
  constructor
  · rintro ⟨r, f, g, hf, hg, hv⟩
    exact ⟨r, f, g, hf, hg, hv.independent⟩
  · rintro ⟨r, f, g, hf, hg, hi⟩
    exact ⟨r,f,g,hf,hg,Repeated.visible_of_independent hc hi⟩

end CasterGTR
