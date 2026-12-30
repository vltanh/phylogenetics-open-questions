module

public import LocusQuartets.PopulationTrial
public import LocusQuartets.FamilyProjection

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Six

open Rates MeasureTheory Filter Topology LocusQuartets.Frame

variable {p : Rates} {agg : Bool} {B T : Tree} {g j : Curve}
    {q : ℝ → ℝ} {t s : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Weights Taxon} {K : Ω → ℕ}

namespace Trial

variable (h : Trial p agg g j B T t s μ Y K)

include h

theorem product : Experiment p agg g j B T t s (Measure.infinitePi (fun _ : ℕ => μ))
    (fun i ω => Y (ω i)) := by
  obtain ⟨b,hb⟩ := h.tests
  refine ⟨b,⟨fun i A C => (h.votes A C).comp (measurable_pi_apply i),?_⟩,
    fun f hf => (hb f hf).1⟩
  intro f hf
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (h.votes _ _).sub (h.votes _ _)
  exact product_strata h.counts.1 hx
    (fun k A => p.mass t s k * (b f k).run (A.indicator 1)) (hb f hf).2

/-- At positive central length, every transversal contributes a
strictly positive integral on the same no-proposal event. -/
theorem no_proposals (hT : FalseTree T) (hg : p.Extends agg g)
    (hs : 0 < s) (hst : s ≤ t) (f : Frame Taxon) (hf : f ∈ disagreements B T) :
    IntegrableOn (fun ω => f.weight (Y ω) - (cross f).weight (Y ω)) {ω | K ω = 0} μ ∧
      0 < ∫ ω in {ω | K ω = 0}, f.weight (Y ω) - (cross f).weight (Y ω) ∂μ := by
  obtain ⟨b,hb⟩ := h.tests
  obtain ⟨h₁,h₂⟩ := mem_disagreements.mp hf
  obtain ⟨hc,hd⟩ := hb f h₁
  rw [ite_eq_right (fun e => no_cross (hT.1.shows e) h₂),ite_eq_left h₂] at hc
  rw [hc] at hd
  have ht := hs.trans_le hst
  have hz : 0 ≤ p.rate * span t s := mul_nonneg p.rate_pos.le (by unfold span; positivity)
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (h.votes _ _).sub (h.votes _ _)
  obtain ⟨hi,he⟩ := Family.stratum_integral (g t s) hz 0 hx (K := K) (μ := μ) (hd 0)
  refine ⟨hi,?_⟩
  change 0 < ∫ ω in {ω | K ω = 0}, X ω ∂μ
  rw [he,hg.1 t s ht hs.le hst]
  norm_num [proposals,guardClock,fair]
  have hp := p.coal_pos
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))))

/-- A zero family vote almost surely would give zero integral on the
no-proposal event. The argument needs no independence across quartets. -/
theorem joint (hB : TrueTree B) (hT : FalseTree T) (hg : p.Extends agg g)
    (hs : 0 < s) (hst : s ≤ t) :
    Joint (Measure.infinitePi (fun _ : ℕ => μ)) (fun i ω => Y (ω i)) B T := by
  refine joint_product B T Y h.votes ?_
  intro h₀
  let X (f : Frame Taxon) (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hi := h.no_proposals hT hg hs hst
  obtain ⟨f,hf,hf'⟩ := Frame.witness (distinct_trees hB hT).symm
  have hp : 0 < ∫ ω in {ω | K ω = 0}, ∑ i ∈ disagreements B T, X i ω ∂μ := by
    rw [integral_finsetSum _ (fun i h => (hi i h).1)]
    exact Finset.sum_pos (fun i h => (hi i h).2) ⟨f,mem_disagreements.mpr ⟨hf,hf'⟩⟩
  have he : (fun ω => ∑ i ∈ disagreements B T, X i ω) =ᵐ[μ.restrict {ω | K ω = 0}]
      (fun _ => 0) := ae_restrict_of_ae h₀
  rw [integral_congr_ae he,integral_zero] at hp
  exact lt_irrefl _ hp

end Trial

theorem PopulationPhase.trial (hp : PopulationPhase p agg g j B T q t)
    (he : Phase p agg g j B T q t) (hb : TrueTree B) (ht : FalseTree T) (hg : p.Extends agg g) :
    TrialPhase p agg g j B T q t := by
  intro s hs hst Ω _ μ _ Y K hx ν W
  have hpos := hs.trans_le hst
  have hc : CopyBound μ Y (p.rate * span t s) := ⟨K,hx.counts,hx.copies⟩
  have hi := hc.integrable (mul_nonneg p.rate_pos.le (by unfold span; positivity)) hx.votes
  obtain ⟨_,h₁,h₂,h₃⟩ := hp s hs hst (ℕ → Ω) ν W hx.product (hc.product 0)
  obtain ⟨e₁,e₂,e₃⟩ := he s hs hst (ℕ → Ω) ν W hx.product
  have eq : population ν (W 0) = population μ Y := population_product hi 0
  rw [eq] at h₁ h₂ h₃
  exact ⟨hi.objective_integrable,fun h => ⟨h₁ h,e₁ h⟩,fun h => ⟨h₂ h,e₂ h⟩,
    fun h => ⟨(h₃ h).1,e₃ h (hx.joint hb ht hg hs hst)⟩⟩

/-- Exact crossing, including the empirical split of probability at
equality, from one-family, count-resolved observations. -/
theorem exact_trial_transition (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ TrialPhase p agg g j B T q t := by
  obtain ⟨q,hq,h⟩ := exact_population_transition hp hb ht hg hj
  exact ⟨q,hq,h.mono fun _ he => ⟨he.1,he.2.1.trial he.2.2 hb ht hg.1⟩⟩

end LocusQuartets.Six
