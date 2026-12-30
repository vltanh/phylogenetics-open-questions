module

public import PairwiseAmbiguity.Mimic

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical
open Filter Topology

/-- `thm:overlap` The rational construction persists throughout a neighborhood. -/
theorem open_alternative (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      ∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v := by
  let r := fidelity .ab_cd a b
  let z := rootScale a w
  let R (v) := residue v (competitor a (z v)) w
  obtain ⟨hd,hz,hs⟩ := center_positive a b w ha hw hbound
  have hw' := (small_weight a b w ha hbound).2
  have hden : ContinuousAt (denominator a w) r := by unfold denominator; fun_prop
  have hnum : ContinuousAt (numerator a w) r := by unfold numerator; fun_prop
  have hz' : ContinuousAt z r := hnum.div hden hd.ne'
  have hc : Continuous (competitor a) := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [competitor,fidelity,alternatives,leftTaxon,rightTaxon,leftSide] <;>
      fun_prop
  have hu : ContinuousAt (fun v => competitor a (z v)) r := hc.continuousAt.comp hz'
  have hR : ContinuousAt R r := by
    apply continuousAt_pi.mpr
    intro i
    have hi := continuousAt_pi.mp hu i
    exact ((continuousAt_apply i r).sub (continuousAt_const.mul hi)).div_const (1-w)
  have hslack : Continuous slack := by unfold slack; fun_prop
  have hs' : ContinuousAt (fun v => slack (R v)) r := hslack.continuousAt.comp hR
  filter_upwards [continuousAt_const.eventually_lt hden hd,continuousAt_const.eventually_lt hz' hz.1,
    hz'.eventually_lt continuousAt_const hz.2,continuousAt_const.eventually_lt hs' hs]
    with v h₁ h₂ h₃ h₄
  obtain ⟨hA,hv⟩ := solve_residue a v w hw' h₁.ne' h₄
  exact ⟨R v,competitor a (z v),hA,
    ⟨_,_,competitor_positive a b (z v) ha ⟨h₂,h₃⟩,rfl⟩,hv⟩

private theorem swap_positive (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    Positive (relabel a) b := by
  refine ⟨fun i => ?_,ha.2⟩
  fin_cases i
  · exact ha.1 0
  · exact ha.1 1
  · exact ha.1 3
  · exact ha.1 2

private theorem swap_A (a : Fin 4 → ℝ) (b : ℝ) :
    exchange (fidelity .ab_cd a b) = fidelity .ab_cd (relabel a) b := by
  funext i
  fin_cases i <;> norm_num [fidelity,exchange,relabel,leftTaxon,rightTaxon,leftSide,mul_comm]

private theorem swap_B (a : Fin 4 → ℝ) (b : ℝ) :
    exchange (fidelity .ac_bd a b) = fidelity .ad_bc (relabel a) b := by
  funext i
  fin_cases i <;> norm_num [fidelity,exchange,relabel,leftTaxon,rightTaxon,leftSide,mul_comm]

/-- `thm:overlap` Both alternative topologies work with the same sufficiently small weight. -/
theorem fixed_overlap (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w)
    (hbound : w < min (slack (fidelity .ab_cd a b)/8)
      (slack (fidelity .ab_cd (relabel a) b)/8)) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v) ∧
      (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = v) := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hbound
  have hC := open_alternative (relabel a) b w (swap_positive a b ha) hw h₂
  rw [← swap_A] at hC
  have hc : Continuous exchange := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [exchange] <;> fun_prop
  filter_upwards [open_alternative a b w ha hw h₁,
    (hc.tendsto (fidelity .ab_cd a b)).eventually hC] with v hB h'
  obtain ⟨u,s,⟨A,c,hA,rfl⟩,⟨C,d,hC,rfl⟩,eq⟩ := h'
  refine ⟨hB,_,_,⟨_,_,swap_positive A c hA,rfl⟩,⟨_,_,swap_positive C d hC,rfl⟩,?_⟩
  have inv : exchange (exchange v) = v := by funext i; fin_cases i <;> rfl
  rw [← swap_A,← swap_B,← inv,← eq]
  funext i
  fin_cases i <;> rfl

/-- `thm:overlap` The common image contains a ball about the original pair vector. -/
theorem overlapping_alternatives (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∃ w eps : ℝ, 0 < w ∧ w < 1 ∧ 0 < eps ∧
      ∀ r, ‖r-fidelity .ab_cd a b‖ < eps →
        (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = r) ∧
        (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = r) := by
  have s₁ := ((quartet_pair_image _).mp ⟨a,b,ha,rfl⟩).1
  have s₂ := ((quartet_pair_image _).mp ⟨_,_,swap_positive a b ha,rfl⟩).1
  obtain ⟨w,hw,hbound⟩ := exists_between (lt_min
    (show 0 < slack (fidelity .ab_cd a b)/8 by positivity)
    (show 0 < slack (fidelity .ab_cd (relabel a) b)/8 by positivity))
  obtain ⟨eps,he,hh⟩ := Metric.eventually_nhds_iff.mp (fixed_overlap a b w ha hw hbound)
  refine ⟨w,eps,hw,(small_weight a b w ha (lt_min_iff.mp hbound).1).2,he,fun r hr => ?_⟩
  exact hh (by rwa [dist_eq_norm])

end PairwiseAmbiguity
