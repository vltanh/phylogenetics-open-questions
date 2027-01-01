module

public import CasterGTR.RepeatedScore
public import CasterGTR.FullTree
public import CasterGTR.Sampling

/-! # An equal-rate single-site estimator on an arbitrary finite taxon set -/

@[expose] public noncomputable section

open Finset MeasureTheory Filter Phylogenetics Caster Wastral

namespace CasterGTR.Repeated

variable {X α Ω : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [MeasurableSpace Ω] [MeasurableSpace α] {σ : SpeciesTree X} {ν : Measure Ω}
  {ρ : Ω → MSCRateField X} {π f g : α → ℝ} {Q : Matrix α α ℝ} {rate : ℝ}

/-- Sample the genealogy and rate field independently. Evolve one column
on that genealogy, starting at stationarity. -/
def geneLaw (σ : SpeciesTree X) (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (π : α → ℝ) (Q : Matrix α α ℝ) : Measure ((MSCSources X × Ω) × (X → α)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod (patternMeasure (siteMass σ ρ (fun _ => π) (fun _ => Q) p))

theorem geneLaw_probability (hρ : IsRateLaw ν ρ) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) : IsProbabilityMeasure (geneLaw σ ν ρ π Q) := by
  have := hρ.probability
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  refine cons_isProbabilityMeasure_bind (measurable_dirac_prod_sum_dirac hm) ?_
  exact (siteMass_prob σ hρ (fun _ => hπ) (fun _ => hnorm) (fun _ => hQ)
    (fun _ => hrev)).mono fun p hp => cons_dirac_prod_patternMeasure_univ hp.1 hp.2 p

variable [MeasurableSingletonClass α]

/-- Every true quartet on the full taxon set has strictly positive expected
margin against each alternative. The substitution rate field may vary by locus. -/
theorem fullGap (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ) (hπ : ∀ i, 0 < π i)
    (hnorm : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    (hf : Mode Q rate f) (hg : Mode Q rate g) (hind : Visible Q f g)
    {q r : QuartetTree X} (hq : Displays (unroot σ.clusters) q) (hr : r ∈ q.alternatives) :
    ∫ z, quartetWeight (weight f g) r z.2 ∂geneLaw σ ν ρ π Q <
      ∫ z, quartetWeight (weight f g) q z.2 ∂geneLaw σ ν ρ π Q := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  obtain ⟨hSv, hx⟩ := hS.isValid
  obtain ⟨B, hB⟩ := bounded f g
  let U := (univ : Finset (Fin 4)).map e
  have hU : U.Nonempty := ⟨e 0, mem_map_of_mem e (mem_univ 0)⟩
  have hs := stationary hQ hrev
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  have hcore := cons_premise3_core hρ hS
    (fun _ H len x => treePatternProb H len π Q x)
    (fun _ H len x => treePatternProb H len π Q x)
    (fun _ H len x => treePatternProb H len π Q x)
    (fun _ => quartetPatternProb π Q) (fun _ => weight f g) (fun _ => gap π Q rate f g)
    (fun _ _ _ hH v => cons_sum_restrict_site hH hQ hs U hU v)
    (fun _ => cons_isPulley_site hrev) (fun _ => cons_isPulley_site hrev)
    (fun _ => symmetric f g) (fun _ => gap_zero π Q rate f g) (fun _ => hasGap π hf hg)
    (fun _ => hB) (fun _ _ hfield => mscGap hπ hnorm hQ hrev hf hg hind hSv hx hfield)
    (fun _ _ _ hH hlen => cons_siteLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev (fun i => (hπ i).le) hnorm hH hlen)
    (fun _ => cons_measurable_siteLaw π Q) (fun _ _ _ _ h => cons_treePatternProb_congr h π Q)
    (fun _ _ _ hH hlen => ⟨cons_treePatternProb_nonneg hlen (fun i => (hπ i).le) hQ,
      cons_treePatternProb_sum hH hQ hs hnorm⟩) hm (fun _ _ _ _ => measurable_const)
  refine liftGap (w := fun _ => weight f g) ν hm
    (siteMass_prob σ hρ (fun _ => hπ) (fun _ => hnorm) (fun _ => hQ) (fun _ => hrev))
    (fun _ => symmetric f g) (fun _ _ _ _ => measurable_const) (fun _ => hB) e hr ?_
  rintro v (rfl | hv)
  · exact hcore.1
  · rw [Set.mem_singleton_iff] at hv
    subst v
    exact hcore.2

/-- Strong consistency of the single-site score for eigenfunctions of equal rate
whose restrictions are independent on a communicating class. Paper `ext:single`. -/
theorem consistent (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ) (hπ : ∀ i, 0 < π i)
    (hnorm : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    (hf : Mode Q rate f) (hg : Mode Q rate g) (hind : Visible Q f g) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fun q => quartetWeight (weight f g) q (z i).2) T)
        (unroot σ.clusters) := by
  have := geneLaw_probability (σ := σ) hρ hπ hnorm hQ hrev
  have hm := measurable_quartetWeight (X := X) (E := MSCSources X)
    (w := fun _ : Ω => weight f g) (fun _ _ _ _ => measurable_const)
  obtain ⟨B, hB⟩ := bounded f g
  refine iid_consistency (μ := geneLaw σ ν ρ π Q)
    (w := fun z q => quartetWeight (weight f g) q z.2) hσ hm (fun q => ?_)
    (fun _ _ => fullGap hσ hρ hπ hnorm hQ hrev hf hg hind)
  refine Integrable.of_bound (hm q).aestronglyMeasurable
    (Fintype.card (X × X × X × X) * max B 0) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_quartetWeight_le (le_max_right _ _)
    (fun a b c d => (hB a b c d).trans (le_max_left _ _)) q z.2

end CasterGTR.Repeated
