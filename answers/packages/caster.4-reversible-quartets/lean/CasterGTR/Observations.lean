module

public import CasterGTR.Refinements
public import CasterGTR.Converse
import CasterGTR.Sampling

/-!
# Observed columns on a binary resolution

The conditional laws of the gene quartet determine one probability measure
on the finite pattern space. Every contrast has its prescribed expectation
under this same law. A nonpositive oriented mean bounds the limiting
probability of a strict win on independent columns.
-/

@[expose] public noncomputable section

open Filter Topology Finset MeasureTheory ProbabilityTheory Phylogenetics Caster
open scoped ENNReal

namespace CasterGTR

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def patternIndicator (z y : Pattern α) : ℝ := if z = y then 1 else 0

private theorem Sample.expand_mean (G : Sample Ω) (hπ : ∀ i, 0 < π i)
    (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (W : Pattern α → ℝ) (n : ℕ) :
    ∑ z, W z * G.mean μ (patternMean π Q (patternIndicator z)) n =
      G.mean μ (patternMean π Q W) n := by
  have hi (z : Pattern α) : Integrable (fun a =>
      W z * patternMean π Q (patternIndicator z) (G.gene n a).split
        (G.gene n a).tips (G.gene n a).edge) μ := by
    apply Integrable.const_mul
    exact Integrable.of_bound
      (measurable_eval _ (pattern_continuous π Q (patternIndicator z)) G n).aestronglyMeasurable
      (∑ y, |patternIndicator z y|) (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs]
        exact pattern_bounded hπ hn hQ _ _ (G.gene n a).tips_nonneg (G.gene n a).edge_pos.le)
  unfold Sample.mean
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun z _ => hi z)]
  simp_rw [← mean_sum]
  have he : (fun y => ∑ z, W z * patternIndicator z y) = W := by
    ext y
    simp [patternIndicator]
  rw [he]

omit [IsProbabilityMeasure μ] in
private theorem Sample.mean_nonneg (G : Sample Ω) (hπ : ∀ i, 0 < π i)
    (hQ : IsRateMatrix Q) (z : Pattern α) (n : ℕ) :
    0 ≤ G.mean μ (patternMean π Q (patternIndicator z)) n := by
  refine integral_nonneg fun a => ?_
  unfold patternMean cons_quartetMean
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    sum_nonneg fun l _ => mul_nonneg ?_ ?_
  · have h := (G.gene n a).tips_nonneg
    exact cons_quartetPatternProb_nonneg (fun i => (hπ i).le) hQ
      (h _) (h _) (h _) (h _) (G.gene n a).edge_pos.le i j k l
  · unfold inOrder patternIndicator
    split <;> simp

private theorem Sample.mean_one (G : Sample Ω) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (n : ℕ) :
    G.mean μ (patternMean π Q (fun _ => 1)) n = 1 := by
  unfold Sample.mean
  simp only [patternMean, cons_quartetMean, inOrder, mul_one, cons_quartetPatternProb_sum hn hQ]
  simp

variable [MeasurableSpace α]

/-- The unconditional law of the observed pattern on resolution n. -/
def Sample.law (R : Sample Ω) (μ : Measure Ω) (π : α → ℝ) (Q : Matrix α α ℝ)
    (n : ℕ) : Measure (Pattern α) :=
  patternMeasure fun z => R.mean μ (patternMean π Q (patternIndicator z)) n

theorem Sample.law_probability (R : Sample Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (n : ℕ) :
    IsProbabilityMeasure (R.law μ π Q n) := by
  have ht := Sample.expand_mean μ R hπ hn hQ (fun _ => 1) n
  simp only [one_mul] at ht
  constructor
  simp only [law, patternMeasure, sum_apply, smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => Sample.mean_nonneg μ R hπ hQ z n), ht]
  rw [Sample.mean_one μ R hn hQ n, ENNReal.ofReal_one]

variable [MeasurableSingletonClass α]

/-- Every real pattern contrast integrates to the genealogy-averaged mean. -/
theorem Sample.law_integral (R : Sample Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (W : Pattern α → ℝ) (n : ℕ) :
    ∫ z, W z ∂R.law μ π Q n = R.mean μ (patternMean π Q W) n := by
  unfold law patternMeasure
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (Sample.expand_mean μ R hπ hn hQ W n)
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Sample.mean_nonneg μ R hπ hQ z n), smul_eq_mul, mul_comm]

private theorem Sample.oriented_integral (R : Sample Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hπ : ∀ i, 0 < π i)
    (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (W : Pattern α → ℝ) (b : Bool) (n : ℕ) :
    ∫ z, oriented b (W z) ∂R.law μ π Q n =
      oriented b (R.mean μ (patternMean π Q W) n) := by
  cases b <;> simp [oriented, integral_neg, R.law_integral μ hπ hn hQ W n]

/-- With negative population margin the opposing score eventually wins
strictly almost surely. -/
theorem Sample.eventually_loses (R : Sample Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (W : Pattern α → ℝ) (b : Bool) (n : ℕ)
    (hmean : oriented b (R.mean μ (patternMean π Q W) n) < 0) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => R.law μ π Q n),
      ∀ᶠ k in atTop, ∑ i ∈ range k, oriented b (W (g i)) < 0 := by
  have := R.law_probability μ hπ hn hQ n
  let f := fun z => oriented b (W z)
  have hm : Measurable f := measurable_of_finite _
  have hi : Integrable f (R.law μ π Q n) := Integrable.of_bound hm.aestronglyMeasurable
    (∑ z, ‖f z‖) (ae_of_all _ fun z => single_le_sum (f := fun z => ‖f z‖)
      (fun _ _ => norm_nonneg _) (mem_univ z))
  rw [← R.oriented_integral μ hπ hn hQ W b n] at hmean
  filter_upwards [iid_average hm hi] with g hg
  filter_upwards [hg.eventually (gt_mem_nhds hmean)] with k hk
  exact lt_of_not_ge fun h => (not_lt_of_ge (div_nonneg h (Nat.cast_nonneg k))) hk

/-- An oriented contrast with nonpositive population mean cannot have
limiting upper success probability above one half. -/
theorem Sample.limsup_wins_le_half (R : Sample Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (W : Pattern α → ℝ) (b : Bool) (n : ℕ)
    (hmean : oriented b (R.mean μ (patternMean π Q W) n) ≤ 0) :
    limsup (fun k => Measure.infinitePi (fun _ : ℕ => R.law μ π Q n)
        {g | 0 < ∑ i ∈ range k, oriented b (W (g i))}) atTop ≤ 1 / 2 := by
  have := R.law_probability μ hπ hn hQ n
  let ν := R.law μ π Q n
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let f := fun z => oriented b (W z)
  have hm : Measurable f := measurable_of_finite _
  have hi : MemLp f 2 ν := MemLp.of_bound hm.aestronglyMeasurable
    (∑ z, ‖f z‖) (ae_of_all _ fun z => single_le_sum (f := fun z => ‖f z‖)
      (fun _ _ => norm_nonneg _) (mem_univ z))
  have same (i : ℕ) : IdentDistrib (fun g : ℕ → Pattern α => f (g i)) f P ν := by
    have mp : MeasurePreserving (fun g : ℕ → Pattern α => g i) P ν :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
    refine ⟨(hm.comp mp.measurable).aemeasurable, hm.aemeasurable, ?_⟩
    change P.map (f ∘ fun g : ℕ → Pattern α => g i) = _
    rw [← Measure.map_map hm mp.measurable, mp.map_eq]
  refine CasterGTR.limsup_wins_le_half (P := P) (X := fun i g => f (g i))
    ((same 0).memLp_iff.mpr hi)
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => f) (fun _ => hm))
    (fun i => (same i).trans (same 0).symm) ?_
  rw [(same 0).integral_eq]
  exact (R.oriented_integral μ hπ hn hQ W b n).trans_le hmean

end CasterGTR
