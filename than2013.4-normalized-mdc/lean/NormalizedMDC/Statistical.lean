module
public import NormalizedMDC.FiniteLaw
public import NormalizedMDC.Main
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
/-! The strong-law step from strict population loss separation to empirical recovery. -/
namespace NormalizedMDC

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-- Average corrected loss of a candidate on the first `n` sampled gene topologies. -/
def empiricalCorrected {Ω : Type*} (G : ℕ → Ω → Fin 15)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n, correctedLoss (quartet (G i ω)) s) / n

/-- A scalar strong law for any loss on the finite gene-topology alphabet. -/
theorem finite_loss_strong_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ) (L : Fin 15 → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ i ∈ Finset.range n, L (G i ω)) / n)
      atTop (𝓝 (∫ ω, L (G 0 ω) ∂μ)) := by
  have hm : Measurable L := measurable_of_finite _
  have hi : Integrable (fun ω => L (G 0 ω)) μ := by
    apply Integrable.of_bound (hm.comp hG).aestronglyMeasurable
      (∑ g : Fin 15, ‖L g‖)
    exact ae_of_all _ (fun ω =>
      Finset.single_le_sum (fun g _ => norm_nonneg (L g)) (Finset.mem_univ (G 0 ω)))
  exact strong_law_ae_real (fun i ω => L (G i ω)) hi
    (fun i j hij => (hindep hij).comp hm hm) (fun i => (hident i).comp hm)

/-- For finite candidate sets, pairwise-independent identically distributed gene draws
suffice for eventual exact recovery whenever the population minimizer is strict. -/
theorem empirical_corrected_eventually_unique
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (E : Fin 15 → ℝ)
    (hmean : ∀ s, (∫ ω, correctedLoss (quartet (G 0 ω)) s ∂μ) = E s)
    (truth : Fin 15) (hgap : ∀ s, s ≠ truth → E truth < E s) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = truth := by
  have hc : ∀ s, ∀ᵐ ω ∂μ,
      Tendsto (fun n => empiricalCorrected G n ω s) atTop (𝓝 (E s)) := by
    intro s
    have h := finite_loss_strong_law μ G hG hindep hident
      (fun g => correctedLoss (quartet g) s)
    rw [hmean s] at h
    exact h
  have hall : ∀ᵐ ω ∂μ, ∀ s,
      Tendsto (fun n => empiricalCorrected G n ω s) atTop (𝓝 (E s)) := by
    rw [ae_all_iff]
    exact hc
  filter_upwards [hall] with ω hω
  have he : ∀ s, ∀ᶠ n in atTop,
      s ≠ truth → empiricalCorrected G n ω truth < empiricalCorrected G n ω s := by
    intro s
    by_cases hs : s = truth
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hs))
    · exact ((hω truth).eventually_lt (hω s) (hgap s hs)).mono (fun _ h _ => h)
  have heall := Filter.eventually_all.mpr he
  filter_upwards [heall] with n hn
  intro s
  constructor
  · intro hs
    by_contra hne
    exact (not_le_of_gt (hn s hne)) (hs truth)
  · intro hs
    subst s
    intro t
    by_cases ht : t = truth
    · rw [ht]
    · exact (hn t ht).le

/-- Strong consistency on the canonical caterpillar MSC law, stated through its
exact expectations, which are calculated by the finite-event kernel. -/
theorem corrected_caterpillar_strong_consistency
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hmean : ∀ s, (∫ ω, correctedLoss (quartet (G 0 ω)) s ∂μ) = correctedScore X Y s) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = trueTree :=
  empirical_corrected_eventually_unique μ G hG hindep hident _ hmean trueTree
    (fun s hs => corrected_cat_strict X Y hX0 hX1 hY0 hY1 s hs)

/-- Strong consistency on the canonical balanced MSC law. -/
theorem corrected_balanced_strong_consistency
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hmean : ∀ s, (∫ ω, correctedLoss (quartet (G 0 ω)) s ∂μ) =
      correctedBalancedScore X Y s) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = rivalTree :=
  empirical_corrected_eventually_unique μ G hG hindep hident _ hmean rivalTree
    (fun s hs => corrected_bal_strict X Y hX0 hX1 hY0 hY1 s hs)

/-- Integrating any real loss against an explicitly specified finite categorical law. -/
theorem integral_finite_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → Fin 15) (hG : Measurable G) (p : Fin 15 → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hlaw : ∀ g, μ (G ⁻¹' {g}) = ENNReal.ofReal (p g)) (L : Fin 15 → ℝ) :
    (∫ ω, L (G ω) ∂μ) = ∑ g, p g * L g := by
  have hm : Measurable L := measurable_of_finite _
  have hi : Integrable L (Measure.map G μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (∑ g : Fin 15, ‖L g‖)
    exact ae_of_all _ (fun g =>
      Finset.single_le_sum (fun j _ => norm_nonneg (L j)) (Finset.mem_univ g))
  rw [← integral_map hG.aemeasurable hm.aestronglyMeasurable, integral_fintype hi]
  apply Finset.sum_congr rfl
  intro g _
  rw [measureReal_def, Measure.map_apply hG (measurableSet_singleton g), hlaw g,
    ENNReal.toReal_ofReal (hp g)]
  rfl

/-- The expectation under an explicitly specified categorical gene-tree law. -/
theorem integral_corrected_of_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → Fin 15) (hG : Measurable G) (p : Fin 15 → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hlaw : ∀ g, μ (G ⁻¹' {g}) = ENNReal.ofReal (p g)) (s : Fin 15) :
    (∫ ω, correctedLoss (quartet (G ω)) s ∂μ) =
      ∑ g, p g * correctedLoss (quartet g) s :=
  integral_finite_law μ G hG p hp hlaw (fun g => correctedLoss (quartet g) s)

/-- Strong consistency with the explicit caterpillar categorical law. No expectation
or convergence conclusion is assumed as a premise. -/
theorem corrected_caterpillar_iid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (catProbability X Y g)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = trueTree := by
  apply corrected_caterpillar_strong_consistency μ G hG hindep hident X Y hX0 hX1 hY0 hY1
  intro s
  exact (integral_corrected_of_law μ (G 0) hG (catProbability X Y)
    (cat_probability_nonneg X Y hX0.le hX1.le hY0.le hY1.le) hlaw s).trans
    (cat_probability_corrected_mean X Y s)

/-- Strong consistency with the explicit balanced categorical law. -/
theorem corrected_balanced_iid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (balProbability X Y g)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = rivalTree := by
  apply corrected_balanced_strong_consistency μ G hG hindep hident X Y hX0 hX1 hY0 hY1
  intro s
  exact (integral_corrected_of_law μ (G 0) hG (balProbability X Y)
    (bal_probability_nonneg X Y hX0.le hX1.le hY0.le hY1.le) hlaw s).trans
    (bal_probability_corrected_mean X Y s)

/-- Empirical average of the original gene-shape weighted MDC criterion. -/
def empiricalWeighted {Ω : Type*} (G : ℕ → Ω → Fin 15) (a b : ℝ)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n,
    geneWeight a b (quartet (G i ω)) * (dc (quartet (G i ω)) (quartet s) : ℝ)) / n

/-- Every positive weighting of the two gene shapes is strongly inconsistent at
one common finite-branch caterpillar law: eventually the balanced rival scores better. -/
theorem weighted_eventually_prefers_rival
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (catProbability (9/10) (9/10) g))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      empiricalWeighted G a b n ω rivalTree < empiricalWeighted G a b n ω trueTree := by
  have hconv : ∀ s, ∀ᵐ ω ∂μ,
      Tendsto (fun n => empiricalWeighted G a b n ω s) atTop
        (𝓝 (score (9/10) (9/10) a b s)) := by
    intro s
    let L : Fin 15 → ℝ := fun g =>
      geneWeight a b (quartet g) * (dc (quartet g) (quartet s) : ℝ)
    have hmean : (∫ ω, L (G 0 ω) ∂μ) = score (9/10) (9/10) a b s := by
      exact (integral_finite_law μ (G 0) hG (catProbability (9/10) (9/10))
        (cat_probability_nonneg _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        hlaw L).trans (cat_probability_weighted_mean _ _ a b s)
    have h := finite_loss_strong_law μ G hG hindep hident L
    rw [hmean] at h
    exact h
  filter_upwards [hconv rivalTree, hconv trueTree] with ω hr ht
  exact hr.eventually_lt ht (universal_witness a b ha hb)

end NormalizedMDC

