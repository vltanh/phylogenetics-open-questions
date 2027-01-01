module

public import CasterGTR.TreeMetric
public import CasterGTR.Caterpillar

/-! # The full coalescent and the quartet clocks have the same distance law -/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Caster Wastral
open Wastral.QuartetSpeciesTree (caterpillar)

namespace CasterGTR.History.Coupling

abbrev Profile := (Finset Leaves × Finset (Finset Leaves)) × (Finset Leaves → ℝ)

def order (b : Bool) (o : Leaves) : Equiv.Perm Leaves :=
  Equiv.ofBijective (label b o) (labels_bijective b o)

def metric (e : Equiv.Perm Leaves) (v : Leaves → ℝ) (r τ h T : ℝ) (p : Profile) : Paths :=
  fun i j => if i = j then 0 else
    rootPath (v ∘ e) r τ h T
      (TimedTree.mrcaHeightOf p.1 p.2 {e.symm i,e.symm j}) (e.symm i) (e.symm j)

private theorem ancestry (G : TimedTree Leaves) (A : Finset Leaves) :
    TimedTree.mrcaHeightOf G.profile.1 G.profile.2 A = G.mrcaHeight A := by
  rw [TimedTree.mrcaHeight_eq]
  unfold TimedTree.mrcaHeightOf
  refine congrArg sInf (Set.image_congr ?_)
  intro D hD
  exact ite_eq_left hD.1

private theorem metric_m (e : Equiv.Perm Leaves) (v : Leaves → ℝ) (r τ h T : ℝ) :
    Measurable (metric e v r τ h T) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hm : Measurable fun p : Profile =>
      TimedTree.mrcaHeightOf p.1 p.2 {e.symm i,e.symm j} :=
    measurable_from_prod_countable_right fun s => TimedTree.measurable_mrcaHeightOf s _
  by_cases hij : i = j
  · simp [metric,hij]
  · simp only [metric,ite_eq_right hij,rootPath]
    fun_prop

private theorem m_comm (e : Equiv.Perm Leaves) (v : Leaves → ℝ) (r τ h T : ℝ)
    (p : Profile) (i j : Leaves) :
    metric e v r τ h T p i j = metric e v r τ h T p j i := by
  by_cases hij : i = j
  · subst j; rfl
  simp only [metric,ite_eq_right hij,ite_eq_right (Ne.symm hij),rootPath,
    pair_comm (e.symm i) (e.symm j)]
  ring

variable {h τ T r : ℝ} {v : Leaves → ℝ}

private theorem quartet_metric (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r : ℝ)
    (hh : 0 < h) (ht : h < τ) (hT : 0 < T) :
    ∀ᵐ ω ∂sourcesLaw, metric (order b o) v r τ h T
      (((caterpillar h T (τ-h) (τ-h) τ (τ+T)).geneTree ω).profile) =
        encode (draw b o v r τ T h (coupled b h T ω)) := by
  filter_upwards [ae_posClocks] with ω hω
  refine paths_ext (fun i j => m_comm _ _ _ _ _ _ _ i j) (fun i => by simp [metric]) ?_
  intro i j hij
  simp only [metric, ite_eq_right hij.ne, ancestry]
  let e := order b o
  have hn : e.symm i ≠ e.symm j := e.symm.injective.ne hij.ne
  have hp : ∀ x y : Leaves, x ≠ y →
      distance (draw b o v r τ T h (coupled b h T ω)) (e x) (e y) =
        rootPath (v ∘ e) r τ h T
          (((caterpillar h T (τ-h) (τ-h) τ (τ+T)).geneTree ω).mrcaHeight {x,y}) x y := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with hx|hx
    · exact rooted_distance v r b o hh.le ht.le hT.le hω x y hx
    · rw [distance_comm, pair_comm x y]
      refine (rooted_distance v r b o hh.le ht.le hT.le hω y x hx).trans ?_
      change rootPath (v ∘ e) _ _ _ _ _ _ _ = _
      unfold rootPath
      ring
  simpa only [Equiv.apply_symm_apply] using (hp _ _ hn).symm

private theorem encode_m : Measurable encode := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hm : Measurable fun g : Raw => mate i g.1 :=
    (measurable_of_finite (mate i)).comp measurable_fst
  by_cases hij : i = j
  · simp [encode,hij]
  · simp only [encode,ite_eq_right hij,distance]
    exact ((measurable_pi_apply i |>.comp measurable_snd.fst).add
      (measurable_pi_apply j |>.comp measurable_snd.fst)).add
      (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_snd.snd)

theorem quartet_metric_law (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r : ℝ)
    (hh : 0 < h) (ht : h < τ) (hT : 0 < T) :
    IdentDistrib
      (fun ω => metric (order b o) v r τ h T
        ((caterpillar h T (τ-h) (τ-h) τ (τ+T)).geneTree ω).profile)
      (fun a => encode (draw b o v r τ T h a)) sourcesLaw law := by
  have ha : Measurable fun ω => metric (order b o) v r τ h T
      ((caterpillar h T (τ-h) (τ-h) τ (τ+T)).geneTree ω).profile :=
    (metric_m ..).comp (QuartetSpeciesTree.measurable_profile_geneTree _)
  have hb : Measurable (fun a => encode (draw b o v r τ T h a)) := encode_m.comp (measurable_draw b o v r τ T h)
  refine ⟨ha.aemeasurable,hb.aemeasurable,Measure.ext fun s hs => ?_⟩
  have hi : Measurable (s.indicator (1 : Paths → ℝ)) := measurable_const.indicator hs
  have eq := coupled_expectation b o v r τ T h (hi.comp encode_m) (C := 1)
    (fun g => by simp only [Function.comp_apply, Set.indicator, Pi.one_apply]; split <;> simp)
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map ha.aemeasurable hi.aestronglyMeasurable,
    integral_map hb.aemeasurable hi.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards [quartet_metric b o v r hh ht hT] with ω hω
  exact congrArg _ hω

private theorem sample_age (σ : SpeciesTree Leaves) :
    ∀ᵐ ω ∂mscSourcesLaw Leaves, ∀ i, (mscGeneTree σ ω).height {i} = speciesHeight σ {i} := by
  apply ae_all_iff.mpr
  intro i
  let j := if i = 0 then 1 else (0 : Leaves)
  have hij : i ≠ j := by unfold j; split <;> simp_all
  have h := ExactClock.pair_heights σ hij
  refine h.quasiMeasurePreserving.ae (p :=
    fun p => p.2.1 = speciesHeight σ {i}) ?_
  apply ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const) |>.mpr
  exact ae_of_all _ fun _ => rfl

def fullMetric (σ : SpeciesTree Leaves) (ρ : MSCRateField Leaves) (e : Equiv.Perm Leaves)
    (ω : MSCSources Leaves) : Paths :=
  treePaths e.symm (mscGeneTree σ ω).tree.clusters (mscSuLength σ ρ (mscGeneTree σ ω))

private theorem full_metric (e : Equiv.Perm Leaves) (hv : ∀ i, 0 < v i) (hr : 0 < r)
    (hh : 0 < h) (ht : h < τ) (hT : 0 < T) :
    (fun ω => metric e v r τ h T
        (((mscGeneTree (species hh ht hT) ω).restrictQuartet
          (Function.Embedding.refl Leaves) (center h T)).profile))
      =ᵐ[mscSourcesLaw Leaves] fullMetric (species hh ht hT) (rates (v ∘ e) r) e := by
  let σ := species hh ht hT
  have hρ := rate_law (v := v ∘ e) (fun i => hv (e i)) hr
  filter_upwards [ae_mscGeneTree_spec σ, sample_age σ] with ω hω hleaf
  obtain ⟨hb,hl,hf⟩ := hω
  have hm := (hb.restrictQuartet_spec hl (Function.Embedding.refl Leaves) (center h T)).2.2.2
  change metric e v r τ h T (((mscGeneTree σ ω).restrictQuartet
    (Function.Embedding.refl Leaves) (center h T)).profile) = fullMetric σ _ e ω
  funext i j
  by_cases hij : i = j
  · simp [metric, fullMetric, treePaths, hij]
  have hn := e.symm.injective.ne hij
  have hc : speciesHeight σ {e.symm i,e.symm j} ≤
      (mscGeneTree σ ω).mrcaHeight {e.symm i,e.symm j} :=
    speciesHeight_le_mrcaHeight σ hf (by rw [hl]; exact subset_univ _)
  have ha := (pair_tip hh ht hT _ _ hn).trans hc
  have hd := (pair_tip hh ht hT _ _ (Ne.symm hn)).trans (by rwa [pair_comm] : speciesHeight σ
    {e.symm j,e.symm i} ≤ (mscGeneTree σ ω).mrcaHeight {e.symm i,e.symm j})
  rw [metric, ite_eq_right hij, ancestry, hm _ (insert_nonempty _ _), Finset.map_refl,
    fullMetric, treePaths, ite_eq_right hij,
    Calibration.path_length σ hρ hb hl hf hn, hleaf, hleaf,
    Calibration.height_self, Calibration.height_self]
  rw [lineage hh ht hT _ _ _ ha, lineage hh ht hT _ _ _ hd]
  unfold rootPath endTip
  ring

/-- The quartet path distances have the full population sampling law. Paper `lem:clocks`. -/
theorem distance_law (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i) (hr : 0 < r)
    (hh : 0 < h) (ht : h < τ) (hT : 0 < T) :
    IdentDistrib
      (fullMetric (species hh ht hT) (rates (v ∘ order b o) r) (order b o))
      (fun a => encode (draw b o v r τ T h a)) (mscSourcesLaw Leaves) law := by
  have hq := marginal_quartet _ _ _ (induced hh ht hT)
  rw [Finset.map_refl, crown_height] at hq
  have h₀ := hq.comp (metric_m (order b o) v r τ h T)
  have h₁ := IdentDistrib.of_ae_eq h₀.aemeasurable_fst (full_metric (order b o) hv hr hh ht hT)
  exact h₁.symm.trans (h₀.trans (quartet_metric_law b o v r hh ht hT))

end CasterGTR.History.Coupling
