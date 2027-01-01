module

public import Caster.Consistency

/-! # Marginalizing a reversible site or site pair to a quartet

The observations keep the genealogy sources and the substitution parameters
as well as the letters. The score uses only the parameters and letters.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Caster Wastral

namespace CasterGTR

variable {X α β Ω : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype β] [MeasurableSpace Ω] {σ : SpeciesTree X} {ν : Measure Ω}
  {ρ : Ω → MSCRateField X} {π : Ω → α → ℝ} {Q : Ω → Matrix α α ℝ}

omit [DecidableEq α] in
theorem stationary {p : α → ℝ} {M : Matrix α α ℝ}
    (hM : IsRateMatrix M) (hr : IsReversible p M) : Phylogenetics.IsStationary p M := by
  intro j
  simp_rw [fun i => hr i j]
  rw [← mul_sum, hM.row_sum, mul_zero]

/-- The conditional site-pattern mass at a draw of the genealogical and
substitution parameters, for any finite alphabet. -/
def siteMass (σ : SpeciesTree X) (ρ : Ω → MSCRateField X) (π : Ω → α → ℝ)
    (Q : Ω → Matrix α α ℝ) (p : MSCSources X × Ω) (x : X → α) : ℝ :=
  treePatternProb (mscGeneTree σ p.1).tree.clusters
    (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) (π p.2) (Q p.2) x

/-- The shared genealogy and parameters make the conditional law a product. -/
def pairMass (σ : SpeciesTree X) (ρ : Ω → MSCRateField X) (π : Ω → α → ℝ)
    (Q : Ω → Matrix α α ℝ) (p : MSCSources X × Ω) (x : X → α × α) : ℝ :=
  siteMass σ ρ π Q p (fun i => (x i).1) * siteMass σ ρ π Q p (fun i => (x i).2)

theorem siteMass_measurable (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπm : ∀ i, Measurable fun ω => π ω i)
    (hQm : ∀ i j, Measurable fun ω => Q ω i j) (x : X → α) :
    Measurable fun p => siteMass σ ρ π Q p x := by
  refine (goodTree_mscGeneTree σ).measurable_comp_prod (Ω' := Ω)
    (fun s z => treePatternProb s.2
      (fun C => ∫ h in z.1 C..TimedTree.parentHeightOf s z.1 C, ρ z.2 (mscBranchAt σ C h) h)
      (π z.2) (Q z.2) x) fun s => ?_
  refine measurable_treePatternProb s.2 (fun C => ?_) (fun a => (hπm a).comp measurable_snd)
    (fun a b => (hQm a b).comp measurable_snd) x
  exact measurable_intervalIntegral_prod (g := fun ω h => ρ ω (mscBranchAt σ C h) h)
    (measurable_pi_apply C) (TimedTree.measurable_parentHeightOf s C)
    (measurable_rate_mscBranchAt σ C hρ.measurable)

theorem pairMass_measurable (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπm : ∀ i, Measurable fun ω => π ω i)
    (hQm : ∀ i j, Measurable fun ω => Q ω i j) (x : X → α × α) :
    Measurable fun p => pairMass σ ρ π Q p x :=
  (siteMass_measurable σ hρ hπm hQm (fun i => (x i).1)).mul
    (siteMass_measurable σ hρ hπm hQm (fun i => (x i).2))

theorem siteMass_prob (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω)) :
    ∀ᵐ p ∂((mscSourcesLaw X).prod ν), (∀ x, 0 ≤ siteMass σ ρ π Q p x) ∧
      ∑ x, siteMass σ ρ π Q p x = 1 := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  exact ⟨cons_treePatternProb_nonneg (hp.2 (ρ p.2) fun D t => (hρ.pos p.2 D t).le)
    (fun i => (hπ p.2 i).le) (hQ p.2), cons_treePatternProb_sum hp.1.1 (hQ p.2)
      (stationary (hQ p.2) (hrev p.2)) (hnorm p.2)⟩

theorem pairMass_prob (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω)) :
    ∀ᵐ p ∂((mscSourcesLaw X).prod ν), (∀ x, 0 ≤ pairMass σ ρ π Q p x) ∧
      ∑ x, pairMass σ ρ π Q p x = 1 := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  exact cons_treePairProb_sum hp.1.1 (hp.2 (ρ p.2) fun D t => (hρ.pos p.2 D t).le)
    (hQ p.2) (stationary (hQ p.2) (hrev p.2)) (fun i => (hπ p.2 i).le) (hnorm p.2)

variable [MeasurableSpace α]

/-- The joint parameter, genealogy and paired-pattern distribution at one locus. -/
def pairLaw (σ : SpeciesTree X) (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (π : Ω → α → ℝ) (Q : Ω → Matrix α α ℝ) :
    Measure ((MSCSources X × Ω) × (X → α × α)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod (patternMeasure (pairMass σ ρ π Q p))

theorem pairLaw_probability (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω))
    (hπm : ∀ i, Measurable fun ω => π ω i) (hQm : ∀ i j, Measurable fun ω => Q ω i j) :
    IsProbabilityMeasure (pairLaw σ ν ρ π Q) := by
  have := hρ.probability
  refine cons_isProbabilityMeasure_bind (measurable_dirac_prod_sum_dirac
    (pairMass_measurable σ hρ hπm hQm)) ?_
  exact (pairMass_prob σ hρ hπ hnorm hQ hrev).mono fun p hp =>
    cons_dirac_prod_patternMeasure_univ hp.1 hp.2 p

variable [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Read a contrast between two quartet resolutions on the full observation.
Summing over the letters first identifies it with the conditional contrast
integrated over the coalescent and the substitution parameters. Paper `lem:transfer`. -/
theorem liftGap (ν : Measure Ω) [IsProbabilityMeasure ν]
    {P : MSCSources X × Ω → (X → β) → ℝ}
    (hP : ∀ x, Measurable fun p => P p x)
    (hp : ∀ᵐ p ∂((mscSourcesLaw X).prod ν), (∀ x, 0 ≤ P p x) ∧ ∑ x, P p x = 1)
    {w : Ω → β → β → β → β → ℝ} {B : ℝ}
    (hsym : ∀ ω, IsQuartetSymmetric (w ω))
    (hwm : ∀ a b c d, Measurable fun ω => w ω a b c d)
    (hB : ∀ ω a b c d, |w ω a b c d| ≤ B)
    (e : Fin 4 ↪ X) {r : QuartetTree X} (hr : r ∈ (quartetABCD.map e.injective).alternatives)
    (hgap : ∀ v ∈ ({toACBD, toADBC} : Set ((β → β → β → β → ℝ) → β → β → β → β → ℝ)),
      0 < ∫ p, ∑ x, P p x * (w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
        v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))) ∂((mscSourcesLaw X).prod ν)) :
    let μ := ((mscSourcesLaw X).prod ν).bind fun p =>
      (Measure.dirac p).prod (patternMeasure (P p))
    ∫ z, quartetWeight (w z.1.2) r z.2 ∂μ <
      ∫ z, quartetWeight (w z.1.2) (quartetABCD.map e.injective) z.2 ∂μ := by
  have hB' : ∀ ω a b c d, |w ω a b c d| ≤ max B 0 := fun ω a b c d =>
    (hB ω a b c d).trans (le_max_left _ _)
  have h₀ := hp.mono fun _ h => h.1
  have h₁ := hp.mono fun _ h => h.2
  have h := @cons_integral_quartetWeight_sub X _ _ β _ _ _ (MSCSources X) Ω _ _
    ((mscSourcesLaw X).prod ν) _ P hP h₀ h₁ w hsym hwm (max B 0) (le_max_right _ _) hB' e
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  dsimp only
  rw [← sub_pos]
  rcases hr with rfl | rfl
  · rw [h (r := quartetACBD) (v := toACBD)
      (fun ω m => cons_quartetWeight_map (hsym ω) e quartetACBD_val (by decide) m)]
    exact hgap toACBD (Set.mem_insert _ _)
  · rw [h (r := quartetADBC) (v := toADBC)
      (fun ω m => cons_quartetWeight_map (hsym ω) e quartetADBC_val (by decide) m)]
    exact hgap toADBC (Set.mem_insert_of_mem _ rfl)

variable [MeasurableSingletonClass α]

/-- For measurable bounded pair weights, the gene-quartet gap transfers
to every displayed quartet on the full species tree. -/
theorem pairFullGap {w : Ω → α × α → α × α → α × α → α × α → ℝ}
    {F : Ω → ℝ → ℝ → ℝ} {B : ℝ}
    (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω))
    (hπm : ∀ i, Measurable fun ω => π ω i) (hQm : ∀ i j, Measurable fun ω => Q ω i j)
    (hwm : ∀ a b c d, Measurable fun ω => w ω a b c d)
    (hsym : ∀ ω, IsQuartetSymmetric (w ω))
    (hgap : ∀ ω, cons_HasGap (quartetPairProb (π ω) (Q ω)) (w ω) (F ω))
    (hzero : ∀ ω L, F ω L 0 = 0) (hpos : ∀ ω L x, 0 < x → 0 < F ω L x)
    (hB : ∀ ω a b c d, |w ω a b c d| ≤ B)
    {q r : QuartetTree X} (hq : Displays (unroot σ.clusters) q) (hr : r ∈ q.alternatives) :
    ∫ z, quartetWeight (w z.1.2) r z.2 ∂pairLaw σ ν ρ π Q <
      ∫ z, quartetWeight (w z.1.2) q z.2 ∂pairLaw σ ν ρ π Q := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  obtain ⟨hSv, hf⟩ := hS.isValid
  let U := (univ : Finset (Fin 4)).map e
  have hU : U.Nonempty := ⟨e 0, mem_map_of_mem e (mem_univ 0)⟩
  have hprob := fun ω (H : Finset (Finset (Fin 4))) (len : Finset (Fin 4) → ℝ)
      (hH : IsBinaryHierarchy H) (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) =>
    cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3) (by decide)
      (by decide) (hQ ω) (hrev ω) (fun i => (hπ ω i).le) (hnorm ω) hH hlen
  have hm := pairMass_measurable σ hρ hπm hQm
  have hcore := cons_premise3_core hρ hS
    (fun ω H len x => treePairProb H len (π ω) (Q ω) x)
    (fun ω H len x => treePairProb H len (π ω) (Q ω) x)
    (fun ω H len x => treePairProb H len (π ω) (Q ω) x)
    (fun ω => quartetPairProb (π ω) (Q ω)) w F
    (fun ω _ _ hH f => cons_sum_restrict_pair hH (hQ ω) (stationary (hQ ω) (hrev ω)) U hU f)
    (fun ω => cons_isPulley_pair (hrev ω)) (fun ω => cons_isPulley_pair (hrev ω))
    hsym hzero hgap hB
    (fun ω _ hfield => (cons_prop1_four (cons_isPulley_pair (hrev ω)) (hsym ω) (hzero ω)
      (hpos ω) (hgap ω) (hB ω) (hprob ω) (cons_measurable_pairLaw _ _) hSv hf hfield).2.2.2)
    hprob (fun ω => cons_measurable_pairLaw _ _)
    (fun _ _ _ _ h x => by
      unfold treePairProb
      rw [cons_treePatternProb_congr h _ _ (fun a => (x a).1),
        cons_treePatternProb_congr h _ _ (fun a => (x a).2)])
    (fun ω _ _ hH hlen => cons_treePairProb_sum hH hlen (hQ ω) (stationary (hQ ω) (hrev ω))
      (fun i => (hπ ω i).le) (hnorm ω)) hm hwm
  apply liftGap ν hm (pairMass_prob σ hρ hπ hnorm hQ hrev) hsym hwm hB e hr
  rintro v (rfl | hv)
  · exact hcore.1
  · rw [Set.mem_singleton_iff] at hv
    subst v
    exact hcore.2

end CasterGTR
