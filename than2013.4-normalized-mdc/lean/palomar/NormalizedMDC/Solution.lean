module

public import NormalizedMDC.Main
public import NormalizedMDC.Correction
public import NormalizedMDC.Uniqueness
public import NormalizedMDC.Statistical

@[expose] public section

namespace NormalizedMDCChallenge
open NormalizedMDC
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem universal_witness (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    score (9/10) (9/10) a b rivalTree < score (9/10) (9/10) a b trueTree := by
  apply NormalizedMDC.universal_witness <;> assumption

theorem true_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b trueTree ↔ phase X Y a b ≤ 0 := by
  apply NormalizedMDC.true_minimizer_iff <;> assumption

theorem rival_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b rivalTree ↔ 0 ≤ phase X Y a b := by
  apply NormalizedMDC.rival_minimizer_iff <;> assumption

theorem normalization_expands (X Y : ℝ) (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hs : 0 ≤ standardPhase X Y) :
    0 < normalizedPhase X Y := by
  apply NormalizedMDC.normalization_expands <;> assumption

theorem normalization_strictly_expands :
    standardPhase (4/5) (4/5) < 0 ∧ 0 < normalizedPhase (4/5) (4/5) := by
  apply NormalizedMDC.normalization_strictly_expands <;> assumption

theorem corrected_cat_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedScore X Y s ≤ correctedScore X Y t) ↔ s = trueTree := by
  apply NormalizedMDC.corrected_cat_minimizer_iff <;> assumption

theorem corrected_bal_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedBalancedScore X Y s ≤ correctedBalancedScore X Y t) ↔ s = rivalTree := by
  apply NormalizedMDC.corrected_bal_minimizer_iff <;> assumption

theorem shape_weight_classification (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedCatScore X Y a b c trueTree ≤ twoSidedCatScore X Y a b c s) ∧
     (∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedBalScore X Y a b c rivalTree ≤ twoSidedBalScore X Y a b c s)) ↔
      c = 4/5 ∧ 2*b = 3*a := by
  apply NormalizedMDC.shape_weight_classification <;> assumption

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
  apply NormalizedMDC.corrected_caterpillar_iid <;> assumption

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
  apply NormalizedMDC.corrected_balanced_iid <;> assumption

theorem weighted_eventually_prefers_rival
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (catProbability (9/10) (9/10) g))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      empiricalWeighted G a b n ω rivalTree < empiricalWeighted G a b n ω trueTree := by
  apply NormalizedMDC.weighted_eventually_prefers_rival <;> assumption

end NormalizedMDCChallenge
