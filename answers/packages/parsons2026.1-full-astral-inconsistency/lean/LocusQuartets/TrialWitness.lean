module

public import LocusQuartets.TrialFrames

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Six Rates MeasureTheory Filter Topology LocusQuartets.Frame
open Root (Split)
open scoped Classical

variable (p : Rates) (agg : Bool) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)

def sectionDraw (k : ℕ) : Species.Draw Record :=
  (central_law p agg ht hs k).draw.choose.bind fun x =>
    (side_law p ht k).draw.choose.map fun y => combine x y y

theorem center_mean (k : ℕ) (F : Vector → ℝ) :
    (sectionDraw p agg ht hs k).mean (fun r => F (r none)) = centralTrial p agg t s k F := by
  simp only [sectionDraw,Species.Draw.mean_bind,Species.Draw.mean_map,combine,Species.Draw.mean_const]
  exact (central_law p agg ht hs k).draw.choose_spec F

theorem side_mean (k : ℕ) (b : Bool) (F : Vector → ℝ) :
    (sectionDraw p agg ht hs k).mean (fun r => F (r (some b))) = sideTrial p t k F := by
  cases b <;> simp only [sectionDraw,Species.Draw.mean_bind,Species.Draw.mean_map,combine,
    Species.Draw.mean_const]
  all_goals exact (side_law p ht k).draw.choose_spec F

theorem section_support (c : Option Bool) (k : ℕ) (F : Vector → ℝ)
    (hf : ∀ x, Counts k x → F x = 0) :
    p.mass t s k * (sectionDraw p agg ht hs k).mean (fun r => F (r c)) = 0 := by
  cases c with
  | none => rw [center_mean,(central_law p agg ht hs k).support _ hf,mul_zero]
  | some b => rw [side_mean,(side_law p ht k).support _ hf,mul_zero]

def projection (T : Six.Tree) (t s : ℝ) (f : Frame Taxon) : Family :=
  if pairs.Whole f then sideFamily p t
  else if (cross f).Shows T then projected p agg .xz t s else projected p agg .xw t s

variable {B T : Six.Tree} (hB : TrueTree B) (hT : FalseTree T)

include hB hT

theorem frame_mean (f : Frame Taxon) (hf : f.Shows B) (k : ℕ) (F : ℝ → ℝ) :
    (sectionDraw p agg ht hs k).mean (fun r => F (value f r)) =
      (projection p agg T t s f k).run F := by
  have hc (r) : value f r = toWeights r {f.x,f.y} {f.z,f.w} -
      toWeights r {f.x,f.z} {f.y,f.w} := rfl
  by_cases hw : pairs.Whole f
  · obtain ⟨ha,j,hj,hd⟩ := whole (hB.1.faces hf) hw
    simp only [hc,toWeights,ha,hd,projection,ite_eq_left hw]
    exact (side_mean p agg ht hs k _ (compare .xy j F)).trans (side_run p ht _ _ hj).symm
  · obtain ⟨ha,hd⟩ := ordered hB hT hf hw
    simp only [hc,toWeights,ha,hd,projection,ite_eq_right hw]
    by_cases he : (cross f).Shows T
    · rw [ite_eq_left he,ite_eq_left he]
      exact (center_mean p agg ht hs k (compare .xy .xz F)).trans
        (projected_run p agg .xz ht hs k F).symm
    · rw [ite_eq_right he,ite_eq_right he]
      exact (center_mean p agg ht hs k (compare .xy .xw F)).trans
        (projected_run p agg .xw ht hs k F).symm

include ht hs in
theorem realize_trial :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : Ω → Weights Taxon) (K : Ω → ℕ),
        Trial p agg (projected p agg .xz) (projected p agg .xw) B T t s μ Y K ∧
          ∀ ω A C, Y ω A C = Y ω C A := by
  let d := sectionDraw p agg ht hs
  let _ : MeasurableSpace (Space d) := ⊤
  let _ : DiscreteMeasurableSpace (Space d) := ⟨fun _ => trivial⟩
  have hz : 0 ≤ p.rate * span t s := mul_nonneg p.rate_pos.le (by unfold span; positivity)
  let μ := sample d (p.rate * span t s)
  let _ : IsProbabilityMeasure μ := probability d _ hz
  let Y (u : Space d) := toWeights (readout d u)
  obtain ⟨hc,hw⟩ := sample_bound (d := d) hz (section_support p agg ht hs)
  refine ⟨Space d,inferInstance,μ,inferInstance,Y,Sigma.fst,
    ⟨hc,(fun _ _ _ _ => MeasurableSet.of_discrete),hw,projection p agg T t s,?_⟩,
    fun ω => symmetric (readout d ω)⟩
  intro f hf
  refine ⟨?_,fun k A _ => ?_⟩
  · unfold projection
    split
    · exact side_reduced p agg ht _
    · rfl
  exact (marginal d _ hz k (value f) A).trans
    (congrArg (_ * ·) (frame_mean p agg ht hs hB hT f hf k (A.indicator 1)))

/-- Simultaneous realizability of the hypotheses at every central
length, including the crossing, for the projected experiment. -/
theorem trial_witness (hp : p.u = 0) :
    ∃ g j, p.Calibrated agg g ∧ Other p agg j ∧
      ∀ t s, 0 < t → 0 ≤ s → s ≤ t →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (Y : Ω → Weights Taxon) (K : Ω → ℕ),
            Trial p agg g j B T t s μ Y K ∧ ∀ ω A C, Y ω A C = Y ω C A :=
  ⟨_,_,projected_calibrated p agg hp,projected_other p agg,
    fun _ _ ht hs _ => realize_trial p agg ht hs hB hT⟩

end LocusQuartets.Coupling
