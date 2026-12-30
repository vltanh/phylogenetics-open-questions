module

public import CorrelatedToB.Fixed

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical
open MeasureTheory ProbabilityTheory

variable {X Γ : Type*} [Fintype X] [DecidableEq X] [Fintype Γ]
  {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}

/-- `lem:point` The Gaussian upper tail at a nonpositive threshold equals one. -/
theorem cut_tail_one (φ n t : ℝ) (ht : t ≤ 0) :
    cutTail φ n t = 1 := by
  have miss (m u : ℝ) : ∀ᵐ x ∂gaussianReal m 1, x ≠ u := by
    have := nullSingletonClass_gaussianReal (μ := m) (v := 1) one_ne_zero
    rw [ae_iff]
    simp
  unfold cutTail
  refine (measureReal_congr (t := Set.univ) ?_).trans probReal_univ
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [miss 0 0] with x hx
    let a := Real.sin (alphaZero φ) * x
    let b := Real.cos (alphaZero φ)
    have hb : b ≠ 0 := (cos_alphaZero_pos φ).ne'
    filter_upwards [miss (muZero φ n) (-a / b),miss (muZero φ n) (a / b)] with y hy hz
    have hp : a + b * y ≠ 0 := fun h => hy ((eq_div_iff hb).mpr (by linarith))
    have hm : a - b * y ≠ 0 := fun h => hz ((eq_div_iff hb).mpr (by linarith))
    exact iff_true_intro (ht.trans_lt (lt_min (sq_pos_of_ne_zero hx)
      (lt_min (sq_pos_of_ne_zero hp) (sq_pos_of_ne_zero hm))))
  simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  exact measurableSet_lt measurable_const (by fun_prop)

/-- `lem:point` Pure counts select the matching line and yield unit cut p-value. -/
theorem pure_line (c : QuartetTree X → ℝ) (s : QuartetTree X) (hs : 0 < c s)
    (h : ∀ r ∈ s.alternatives, c r = 0) :
    (∀ r ∈ s.alternatives, lineStat c s < lineStat c r) ∧ cutPValue c s = 1 := by
  have h0 : lineStat c s = 0 := by
    unfold lineStat
    rw [sum_eq_zero (fun r hr => by rw [h r hr,zero_mul]),sum_eq_zero h]
    ring
  constructor
  · intro r hr
    obtain ⟨he,hn⟩ := QuartetTree.mem_alternatives.mp hr
    have hs' := QuartetTree.mem_alternatives.mpr ⟨he.symm,hn.symm⟩
    have hz (t) (ht : t ∈ r.alternatives) (hts : t ≠ s) : c t = 0 :=
      h t (QuartetTree.mem_alternatives.mpr ⟨(QuartetTree.mem_alternatives.mp ht).1.trans he,hts⟩)
    rw [h0,lineStat,sum_eq_single s (fun t ht hts => by rw [hz t ht hts,zero_mul])
      (fun hn => absurd hs' hn),sum_eq_single s hz (fun hn => absurd hs' hn),sub_self,zero_add]
    exact mul_pos (by norm_num) (mul_pos hs (Real.log_pos (by norm_num)))
  refine cut_tail_one _ _ _ ?_
  unfold cutStat
  let F (r : {u // u ∈ treesOn s.taxa}) := lineStat c r.val
  have hle := ciInf_le (Set.finite_range F).bddBelow (⟨s,mem_treesOn.mpr rfl⟩ : {u // u ∈ treesOn s.taxa})
  exact hle.trans h0.le

/-- `lem:null` A positive matching probability suffices for cut acceptance and correct line selection. -/
theorem supported_cut (hd : IsDist dist) (hs : QuartetTests.DisplaysOne dist sides)
    (s : QuartetTree X)
    (hne : ∀ r ∈ s.alternatives, displayCF dist sides r ≠ displayCF dist sides s)
    (heq : ∀ r ∈ s.alternatives, ∀ t ∈ s.alternatives, displayCF dist sides r = displayCF dist sides t)
    (hpos : 0 < displayCF dist sides s) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => iidProb dist n fun ω =>
      (∀ r ∈ s.alternatives, lineStat (quartetCount sides ω) s < lineStat (quartetCount sides ω) r) ∧
        a n ≤ cutPValue (quartetCount sides ω) s) atTop (𝓝 1) := by
  by_cases hp : ∀ r ∈ treesOn s.taxa, 0 < displayCF dist sides r
  · exact QuartetTests.cutTest_null hd hs hne heq hp ha
  push Not at hp
  obtain ⟨u,hu,hu0⟩ := hp
  have hu' := QuartetTree.mem_alternatives.mpr ⟨mem_treesOn.mp hu,
    (show u ≠ s from fun h => absurd (h ▸ hu0) hpos.not_ge)⟩
  have absent (g : Γ) (hg : dist g ≠ 0) (r : QuartetTree X) (hr : r ∈ s.alternatives) :
      ¬ Displays (sides g) r := by
    intro h
    have hr0 := le_antisymm ((heq r hr u hu').le.trans hu0) (QuartetTests.displayCF_nonneg hd r)
    unfold displayCF at hr0
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => ite_nonneg (hd.1 i) le_rfl)).mp hr0 g (mem_univ _)
    exact hg (by simpa [h] using hz)
  have all (g : Γ) (hg : dist g ≠ 0) : Displays (sides g) s := by
    obtain ⟨r,⟨hr,hd⟩,_⟩ := hs g hg _ s.card_taxa
    by_cases h : r = s
    · exact h ▸ hd
    exact absurd hd (absent g hg r (QuartetTree.mem_alternatives.mpr ⟨mem_treesOn.mp hr,h⟩))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,ha.eventually (gt_mem_nhds zero_lt_one)] with n hn han
  rw [← iidProb_true hd n]
  unfold iidProb
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : ∏ i, dist (ω i) = 0
  · simp [hω]
  have hw (i) := prod_ne_zero_iff.mp hω i (mem_univ _)
  have hc : 0 < quartetCount sides ω s := by
    simpa [quartetCount,all _ (hw _)] using hn
  have hz (r) (hr : r ∈ s.alternatives) : quartetCount sides ω r = 0 := by
    simp [quartetCount,absent _ (hw _) r hr]
  obtain ⟨h1,h2⟩ := pure_line _ s hc hz
  rw [ite_eq_left trivial,ite_eq_left ⟨h1,han.le.trans h2.ge⟩]

end CorrelatedToB
