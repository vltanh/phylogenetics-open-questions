module

public import LocusQuartets.SpeciesBirthMixture

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded MeasureTheory

variable {α : Type*} [DecidableEq α] [Finite α] {B : Full α}

namespace Clock

variable (p : Clock B) {f : Frame α} (hf : f.Shows B.topology) (agg : Bool)

/-- Uniform variable on the proposal quantile interval of a species branch.
The total mass is the probability that the proposal falls in this window. -/
def zone (s : Site B) : Measure ℝ :=
  volume.restrict (Set.Ico (p.cdf s.start) (p.cdf s.stop))

instance (s : Site B) : IsFiniteMeasure (p.zone s) := by unfold zone; infer_instance

omit [Finite α] in
theorem zone_weight (s : Site B) : (p.zone s).real Set.univ = p.window s := by
  rw [zone, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,Real.volume_real_Ico]
  exact max_eq_left (p.window_ge s)

/-- Test the score on a specified birth branch, integrating the duplication
time. The daughter deadline is the remaining time on that branch. -/
def birthRow (s : Site B) (F : ℝ → ℝ) :=
  ∫ u, if hm : s.tree.count (focus f) = 3 ∨ s.tree.count (focus f) = 4 then
    s.internal agg hf hm ((s.holding p).stop u) F
  else s.external agg hf F ∂p.zone s

theorem birth_mixture (s : Site B) : Mixture agg (p.window s) (p.birthRow hf agg s) := by
  rw [← p.zone_weight]
  by_cases hm : s.tree.count (focus f) = 3 ∨ s.tree.count (focus f) = 4
  · let a := s.tree.inputs (focus f) s.valid
    let ν := fun x => Tree.conditionedInputs s.valid hm consecutive ((s.holding p).stop x)
    let q := fun (i : a.space) x => Quiet.shared
      (s.daughter hf hm ((s.holding p).stop x) (a.value i))
    have h := Mixture.finite_kernel (agg := agg) (p.zone s) (fun i x => (ν x).prob i) q
      (fun i => (s.holding p).posterior_measurable _ _ _ i)
      (fun i x => (ν x).nonneg i) (fun x => (ν x).total)
      (fun i F => (s.holding p).shared_integrable (p.zone s)
        (s.daughter hf hm .unbounded (a.value i)) agg F)
    apply h.congr
    intro F
    simp only [birthRow,dite_eq_left hm,Site.internal_eq]
    rfl
  · have hc := (s.tree.count_mono (focus f)).trans_eq (focus_card f)
    obtain ⟨q,hq⟩ := s.external_quiet agg hf (by omega)
    refine ⟨p.zone s,inferInstance,fun _ => q,rfl,fun F => ⟨integrable_const _,?_⟩⟩
    simp only [birthRow,dite_eq_right hm,hq]

/-- The branch carries one active locus before the proposal. Its per-slot
birth and loss probabilities are λ/R and μ/R. -/
def onSite (s : Site B) (F : ℝ → ℝ) :=
  p.birth / p.rate * p.birthRow hf agg s F +
  p.loss / p.rate * (p.window s * s.loss f agg F)

theorem site_mixture (s : Site B) :
    Mixture agg ((p.birth / p.rate + p.loss / p.rate) * p.window s) (p.onSite hf agg s) := by
  rw [add_mul]
  obtain ⟨q,hq⟩ := s.loss_quiet f agg
  have hl : Mixture agg (p.window s) (fun F => p.window s * s.loss f agg F) := by
    simpa only [mul_one,hq] using (Mixture.point q agg).scale (p.window_ge s)
  exact ((p.birth_mixture hf agg s).scale (div_nonneg p.birth_ge p.rate_ge)).add
    (hl.scale (div_nonneg p.loss_ge p.rate_ge))

theorem sites_mixture (L : List (Site B)) :
    Mixture agg ((p.birth / p.rate + p.loss / p.rate) * p.total L)
      (fun F => (L.map (fun s => p.onSite hf agg s F)).sum) := by
  induction L with
  | nil => simpa [total] using Mixture.zero agg
  | cons s L ih =>
    simpa only [total,List.map_cons,List.sum_cons,mul_add] using (p.site_mixture hf agg s).add ih

/-- The first proposal, with the ordinary clock silent. Inactive slots
leave the ancestral coalescent on the original set of mothers. -/
def quiet (F : ℝ → ℝ) :=
  p.miss * Mother.miss B f agg F +
    (B.sites.map (fun s => p.onSite hf agg s F)).sum

theorem quiet_mixture : Mixture agg 1 (p.quiet hf agg) := by
  have h : Mixture agg p.miss (fun F => p.miss * Mother.miss B f agg F) := by
    simpa only [mul_one,Quiet.run,Mother.fair_cycle,Mother.miss_fair] using
      (Mixture.point (.ordinary Mother.fairMenu) agg).scale p.miss_ge
  have ht := h.add (p.sites_mixture hf agg B.sites)
  rw [show p.miss + (p.birth / p.rate + p.loss / p.rate) * p.total B.sites = 1
      from sub_add_cancel _ _] at ht
  exact ht

/-- The residual report is sampled only when the ordinary clock rings.
It gives the split counts on one common genealogy. -/
def oneRow (d : LocusQuartets.Draw (Report 1)) (F : ℝ → ℝ) :=
  guardClock p.ordinary B.tree.height (p.quiet hf agg F) (d.run (fun r => F r.diff))

theorem single (d : LocusQuartets.Draw (Report 1)) {b : Menu 1}
    (h : ∀ F, b.run F = p.oneRow hf agg d F) : Single agg p.exposure b := by
  obtain ⟨ν,_,q,hw,hq⟩ := p.quiet_mixture hf agg
  refine ⟨ν,isProbabilityMeasure_iff_real.mpr hw,q,d.menu Report.pure,fun F => ⟨(hq F).1,?_⟩⟩
  rw [h,oneRow,(hq F).2,d.report,guardClock,guardClock,exposure]
  rw [neg_mul,neg_mul,one_mul]

end Clock
end LocusQuartets.Species
