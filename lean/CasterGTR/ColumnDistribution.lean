module

public import CasterGTR.PathDistribution
public import CasterGTR.Bridges

/-! # The column law as a marginal of the full tree experiment -/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Caster Wastral

namespace CasterGTR.History.Coupling

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}
  {τ T r : ℝ} {v : Leaves → ℝ}

set_option maxHeartbeats 1500000 in
/-- The two samplers give the same probability to each leaf pattern. Paper `lem:clocks`. -/
theorem observable_law (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i) (hr : 0 < r)
    (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) (hrev : IsReversible π Q) (z : Pattern α) :
    let σ := species (width_pos hτ n) (width_lt hτ n) hT
    let e := order b o
    let ρ := rates (v ∘ e) r
    (∫ ω, treePatternProb (mscGeneTree σ ω).tree.clusters
      (mscSuLength σ ρ (mscGeneTree σ ω)) π Q (z ∘ e) ∂mscSourcesLaw Leaves) =
    (sample b o v r τ T).mean law (patternMean π Q (patternIndicator z)) n := by
  intro σ e ρ
  let d := draw b o v r τ T (width τ n)
  have h := distance_law b o hv hr (width_pos hτ n) (width_lt hτ n) hT
  have hx : ∀ᵐ a ∂law, 0 < (d a).2.2 := by
    filter_upwards [sample_exact b o v r τ T hv hr hτ hT] with a ha
    dsimp only [d]
    rw [← ha n]
    exact ((sample b o v r τ T).gene n a).edge_pos
  have hu : ∀ᵐ ω ∂mscSourcesLaw Leaves, uniqueSplit (fullMetric σ ρ e ω) :=
    h.symm.ae_snd (p := uniqueSplit) uniqueSplit_m (hx.mono fun a ha => unique_pos (d a) ha)
  have hm : Measurable (probAt π Q z) :=
    (continuous_prod_of_discrete_left.mpr
      (fun q => pattern_continuous π Q (patternIndicator z) q)).measurable
  refine Eq.trans ?_ ((h.comp (hm.comp decode_m)).integral_eq.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hu,cons_ae_mscGeneTree σ] with ω hω hc
    have hρ := rate_law (v := v ∘ e) (fun i => hv (e i)) hr
    have hl := hc.2 ρ (fun D s => (hρ.pos () D s).le)
    exact site_decode _ e.symm hc.1 hl hω hrev z
  · refine integral_congr_ae ?_
    filter_upwards [hx,sample_exact b o v r τ T hv hr hτ hT] with a ha he
    change probAt π Q z (decode (encode (d a))) = _
    rw [decode_encode (d a) ha.le (unique_pos _ ha)]
    unfold d
    rw [← he n]
    rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem observed (σ : SpeciesTree Leaves) {ρ : MSCRateField Leaves}
    (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (z : Pattern α) :
    (∫ p, patternIndicator z p.2 ∂Repeated.geneLaw σ (Measure.dirac ()) (fun _ => ρ) π Q) =
    ∫ ω, treePatternProb (mscGeneTree σ ω).tree.clusters (mscSuLength σ ρ (mscGeneTree σ ω))
        π Q z ∂mscSourcesLaw Leaves := by
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  have hp := siteMass_prob (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => hπ) (fun _ => hn) (fun _ => hQ) (fun _ => hrev)
  have hf : Measurable (fun p : (MSCSources Leaves × Unit) × Pattern α => patternIndicator z p.2) :=
    (measurable_of_finite (patternIndicator z)).comp measurable_snd
  refine (cons_integral_bind_pattern hm (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
    hf (C := 1) (fun p => by unfold patternIndicator; split <;> simp)).trans ?_
  simp only [patternIndicator,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq, mem_univ,ite_true]
  rw [Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
    (hm z).aestronglyMeasurable]
  rfl

/-- The column marginal is the compact locus law after relabeling. Paper `lem:clocks`. -/
theorem column_law (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i) (hr : 0 < r)
    (hτ : 0 < τ) (hT : 0 < T) (n : ℕ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) :
    let σ := species (width_pos hτ n) (width_lt hτ n) hT
    let e := order b o
    let ρ := rates (v ∘ e) r
    (Repeated.geneLaw σ (Measure.dirac ()) (fun _ => ρ) π Q).map (fun p => p.2 ∘ e.symm) =
      CasterGTRStatement.locus π Q b o v r τ T n := by
  intro σ e ρ
  let G := Repeated.geneLaw σ (Measure.dirac ()) (fun _ => ρ) π Q
  let f := fun p : (MSCSources Leaves × Unit) × Pattern α => p.2 ∘ e.symm
  have hf : Measurable f := (measurable_of_finite (fun y : Pattern α => y ∘ e.symm)).comp measurable_snd
  have hρ := rate_law (v := v ∘ e) (fun i => hv (e i)) hr
  have hG : IsProbabilityMeasure G := Repeated.geneLaw_probability hρ hπ hn hQ hrev
  have hP : IsProbabilityMeasure (G.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hG
  let R := sample b o v r τ T
  have hR := R.law_probability law hπ hn hQ n
  rw [CasterGTRStatement.locus_eq b o hv hr hτ hT]
  change G.map f = R.law law π Q n
  refine Measure.ext_of_singleton fun z => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hi : ({z} : Set (Pattern α)).indicator (1 : Pattern α → ℝ) = patternIndicator z := by
    ext x
    simp [Set.indicator,patternIndicator,eq_comm]
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one (measurableSet_singleton _),
    ← integral_indicator_one (measurableSet_singleton _),hi,
    integral_map hf.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    R.law_integral law hπ hn hQ]
  refine Eq.trans (integral_congr_ae ?_) ((observed σ hρ hπ hn hQ hrev (z ∘ e)).trans
    (observable_law b o hv hr hτ hT n hrev z))
  exact ae_of_all _ fun p => by
    have hi' : z = p.2 ∘ e.symm ↔ z ∘ e = p.2 := by
      constructor
      · intro h
        rw [h,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
      · intro h
        rw [← h,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    simp only [f,patternIndicator,hi']

end CasterGTR.History.Coupling
