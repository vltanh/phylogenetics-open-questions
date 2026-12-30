module

public import LocusQuartets.Decisions
public import LocusQuartets.Half

@[expose] public noncomputable section

namespace LocusQuartets.Six

open LocusQuartets.Frame Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

section
open Rates
variable {Ω : Type*}

def vote (W : ℕ → Ω → Weights Taxon) (B T : Tree) (i : ℕ) (ω : Ω) :=
  ∑ f ∈ disagreements B T, difference W f i ω

variable [MeasurableSpace Ω]

/-- Assumptions for the centered limit theorem. In a single-family
trial, the event of no proposals rules out a zero vote almost surely. -/
def Joint (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon) (B T : Tree) :=
  iIndepFun (vote W B T) μ ∧
    (∀ i, IdentDistrib (vote W B T i) (vote W B T 0) μ μ) ∧
    ¬ (∀ᵐ ω ∂μ, vote W B T 0 ω = 0)

def Marginals (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon)
    (B : Tree) (b : Frame Taxon → Family) (z : ℝ) :=
  (∀ i A C, Measurable (fun ω => W i ω A C)) ∧
  ∀ f : Frame Taxon, f.Shows B → Replicates μ (difference W f) ((b f).events z)

/-- Project the score observations to true-versus-alternative frames.
The resolving branches for a quartet containing sisters have length at
least t. All other frames use the two transversal contrasts. -/
def Experiment (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (t s : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℕ → Ω → Weights Taxon) :=
  ∃ b, Marginals μ W B b (p.rate * span t s) ∧
    ∀ f, f.Shows B → if pairs.Whole f then Reduced agg (p.clock * span t s) (p.coal*t) (b f)
      else b f = if (cross f).Shows T then g t s else j t s

/-- The exact outcome at every positive central length in the given range. -/
def Phase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree) (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon), Experiment p agg g j B T t s μ W →
      (s < q t → Selects μ W (fun U => U = T)) ∧
      (q t < s → Selects μ W (fun U => U = B)) ∧
      (s = q t → Joint μ W B T → Selects μ W (fun U => U = B ∨ U = T) ∧ Half μ W B ∧ Half μ W T)

/-- All optimizers of the expected objective at every allowed central
length. At equality the empirical optimizers eventually lie among them. -/
def PopulationPhase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon), Experiment p agg g j B T t s μ W →
      CopyBound μ (W 0) (p.rate * span t s) →
      (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
      (s < q t → ∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧
      (q t < s → ∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧
      (s = q t → (∀ U, Optimal (population μ (W 0)) U ↔ U = B ∨ U = T) ∧
        Selects μ W (fun U => U = B ∨ U = T))

end

variable {B T : Tree} {Ω : Type*} {W : ℕ → Ω → Weights Taxon}

theorem vote_mean (B T : Tree) (ω : Ω) (W : ℕ → Ω → Weights Taxon) (n : ℕ) :
    scores W ω n B - scores W ω n T = 2 * sampleMean (vote W B T) ω n := by
  simp only [scores_sub,sampleMean,vote,← Finset.sum_div]
  rw [Finset.sum_comm]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {b : Frame Taxon → Family} {z F J : ℝ}

theorem Marginals.limits (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32) :
    ∀ᵐ ω ∂μ, ∀ f : Frame Taxon, f.Shows B →
      Tendsto (sampleMean (difference W f) ω) atTop (𝓝 ((b f).mean z)) := by
  simp only [eventually_all]
  exact fun f hf => (b f).sample_limit hz hs (h.2 f hf)

theorem Marginals.choose_true (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T F J (fun f => (b f).mean z)) (hf : 0 < F) (hj : 0 < J) :
    Selects μ W (fun U => U = B) := by
  apply unanimous h.1
  intro f he
  filter_upwards [h.limits hz hs] with ω hw
  exact (tendsto_order.mp (hw f he)).1 0 (hc.true_positive hf hj f he)

theorem Marginals.choose_false (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T F J (fun f => (b f).mean z)) (hf : F < 0) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) : Selects μ W (fun U => U = T) := by
  apply unanimous h.1
  intro f he
  filter_upwards [h.limits hz hs] with ω hw
  exact hc.false_positive hf hj hb ht hw f he

theorem Marginals.tie (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T 0 J (fun f => (b f).mean z)) (ht : FalseTree T) :
    MemLp (vote W B T 0) 2 μ ∧ (∫ ω, vote W B T 0 ω ∂μ) = 0 := by
  have hv (f : Frame Taxon) (hf : f ∈ disagreements B T) :=
    h.2 f (mem_disagreements.mp hf).1
  have hx (f : Frame Taxon) (hf : f ∈ disagreements B T) :=
    (b f).sample_integral hz hs (hv f hf) 0
  refine ⟨memLp_finsetSum (f := fun f => difference W f 0) _
    (fun f hf => (b f).sample_second hz hs (hv f hf) 0),?_⟩
  unfold vote
  rw [integral_finsetSum _ (fun f hf => (hx f hf).1)]
  exact Finset.sum_eq_zero fun f hf => (hx f hf).2.trans (hc.tie_zero ht f hf)

theorem Marginals.leading (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T 0 J (fun f => (b f).mean z)) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ U : Tree, U ≠ B → U ≠ T →
      scores W ω n U < scores W ω n B := by
  filter_upwards [h.limits hz hs] with ω hw
  simp only [eventually_all]
  intro U h₁ h₂
  have hp := hc.tie_other hj hb ht h₁ h₂
  have hl := tendsto_finsetSum (disagreements B U)
    (fun f hf => hw f (mem_disagreements.mp hf).1)
  filter_upwards [(tendsto_order.mp hl).1 0 hp] with n hn
  rw [← sub_pos,scores_sub]
  exact mul_pos (by norm_num) hn

end LocusQuartets.Six
