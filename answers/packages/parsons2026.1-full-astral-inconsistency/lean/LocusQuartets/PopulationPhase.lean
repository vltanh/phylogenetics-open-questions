module

public import LocusQuartets.PopulationProduct
public import LocusQuartets.Recovery

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Six

open LocusQuartets.Frame MeasureTheory Filter Topology Rates
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℕ → Ω → Weights Taxon} {Y : Weights Taxon}
    {B T : Tree} {b : Frame Taxon → Family} {z F J : ℝ}

theorem Marginals.population_comparisons (h : Marginals μ W B b z)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hi : IntegrableWeights μ (W 0))
    (hc : comparisons B T F J (fun f => (b f).mean z)) :
    comparisons B T F J (fun f => f.weight (meanWeights μ (W 0)) -
      (cross f).weight (meanWeights μ (W 0))) := by
  intro f hf
  have he := (b f).sample_integral hz hs (h.2 f hf) 0
  have hd := (hi.contrast f).trans he.2
  simpa only [hd] using hc f hf

private theorem third (f : Frame Taxon) :
    let g := cross (flip f)
    f.weight Y - (cross f).weight Y =
      ((flip g).weight Y - (cross (flip g)).weight Y) -
        (g.weight Y - (cross g).weight Y) := by
  dsimp only
  rw [flip_weight]
  change _ = ( _ - Y {f.x,f.z} {f.w,f.y}) - (_ - Y {f.x,f.y} {f.w,f.z})
  rw [Set.pair_comm f.w f.y,Set.pair_comm f.w f.z,sub_sub_sub_cancel_left]
  rfl

/-- Below the crossing, a grouped transversal beats the true split
by −F and the other mixed split by J−F. -/
theorem comparisons.grouped
    (h : comparisons B T F J (fun f => f.weight Y - (cross f).weight Y))
    (hf : F < 0) (hj : 0 < J) (hb : TrueTree B) (ht : FalseTree T)
    (f : Frame Taxon) (hs : f.Shows T) : 0 < f.weight Y - (cross f).weight Y := by
  by_cases he : pairs.Whole f
  · have hp := h f (hb.1.shows he)
    rwa [ite_eq_left he] at hp
  rcases (f.one_of B).resolve_left (distinct_on_blocks hb ht f hs he) with hc | ho
  · have hn : ¬ pairs.Whole (cross f) := fun e => no_cross hs (ht.1.shows e)
    have hk := h (cross f) hc
    rw [ite_eq_right hn,ite_eq_left (show (cross (cross f)).Shows T from hs)] at hk
    exact sub_pos.mpr (sub_neg.mp (hk.trans_lt hf))
  · let g := cross (flip f)
    have hm : (cross g).Shows T := (f.flip_iff T).mpr hs
    have hn : ¬ pairs.Whole g := fun e => no_cross (ht.1.shows e) hm
    have hh := h g ho
    rw [ite_eq_right hn,ite_eq_left hm] at hh
    have h' := h (flip g) ((g.flip_iff B).mpr ho)
    rw [ite_eq_right (mt (pairs.whole_flip g).mp hn),ite_eq_right (no_both hm)] at h'
    rw [third f]
    exact sub_pos.mpr ((hh.trans_lt hf).trans (hj.trans_eq h'.symm))

omit [IsProbabilityMeasure μ] in
theorem population_tie (hi : IntegrableWeights μ (W 0))
    (hc : comparisons B T 0 J (fun f => f.weight (meanWeights μ (W 0)) -
      (cross f).weight (meanWeights μ (W 0)))) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) (U : Tree) :
    Optimal (population μ (W 0)) U ↔ U = B ∨ U = T := by
  have he : population μ (W 0) B = population μ (W 0) T := by
    rw [← sub_eq_zero,hi.population_sub,Finset.sum_eq_zero (hc.tie_zero ht),mul_zero]
  have ho (V : Tree) (hn : V ≠ B) (hm : V ≠ T) :
      population μ (W 0) V < population μ (W 0) B := by
    rw [← sub_pos,hi.population_sub]
    exact mul_pos (by norm_num) (hc.tie_other hj hb ht hn hm)
  constructor
  · intro hu
    by_contra! hn
    exact (ho U hn.1 hn.2).not_ge (hu B)
  · intro hu V
    have hu' : population μ (W 0) U = population μ (W 0) B := by
      rcases hu with rfl | rfl
      · rfl
      · exact he.symm
    rw [hu']
    by_cases e : V = B
    · rw [e]
    by_cases e' : V = T
    · rw [e',he]
    exact (ho V e e').le

/-- Excluding every tree outside the tied pair uses only marginal
convergence. Independence of the joint vote enters the half probabilities. -/
theorem Marginals.select_pair (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T 0 J (fun f => (b f).mean z)) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) :
    Selects μ W (fun U => U = B ∨ U = T) := by
  suffices hh : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Wins (fun U => U = B ∨ U = T) (scores W ω n) from
    ⟨hh,probability_limit (measurable_wins h.1) hh⟩
  filter_upwards [h.leading hz hs hc hj hb ht] with ω hω
  filter_upwards [hω] with n hn
  intro U hu
  by_contra! hne
  exact (not_lt.mpr (hu B)) (hn U hne.1 hne.2)

variable {p : Rates} {agg : Bool} {g j : Curve}

theorem population_phase {q : ℝ → ℝ} (hb : TrueTree B) (ht : FalseTree T)
    (hc : ∀ᶠ t in 𝓝[>] 0, Crossing (p.response g) q t) (ho : Other p agg j) :
    ∀ᶠ t in 𝓝[>] 0, PopulationPhase p agg g j B T q t := by
  filter_upwards [small p,hc,ho.1.against_other ho.2] with t hs hq hj
  intro s hp hst Ω _ μ _ W he hcopies
  have hm := hs s hp hst
  obtain ⟨b,hw,hf⟩ := he.comparisons hm
  have hi := hcopies.integrable hm.1 (hw.1 0)
  have hv := hw.population_comparisons hm.1 hm.2.1 hi hf
  have hu := hj s hp hst
  refine ⟨hi.objective_integrable,?_,?_,?_⟩
  · exact fun hl => hi.unique (hv.grouped (hq.2.2.2.1 _ hp.le hl) hu hb ht)
  · exact fun hr => hi.unique (hv.true_positive (hq.2.2.2.2 _ hr hst) hu)
  · intro e
    have heq : p.response g t s = 0 := by rw [e,hq.2.2.1]
    rw [heq] at hf hv
    exact ⟨population_tie hi hv hu hb ht,hw.select_pair hm.1 hm.2.1 hf hu hb ht⟩

theorem exact_population_transition (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ PopulationPhase p agg g j B T q t ∧
      Phase p agg g j B T q t := by
  obtain ⟨q,hq,hc⟩ := hg.boundary hp
  exact ⟨q,hq,hc.and ((population_phase hb ht hc hj).and (phase hb ht hc hj))⟩

end LocusQuartets.Six
