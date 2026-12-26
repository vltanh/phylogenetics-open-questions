module
public import RMNetwork.Statistics
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory

open scoped NNReal

private lemma coordinate_tail {Ω : Type*} [MeasurableSpace Ω] {D : Type}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i)
    (i : D) (r : ℕ) (hr : 0 < r) :
    μ.real {ω | 1/(r:ℝ)^2 < |average X r ω i - s i|} ≤
      2 * Real.exp (-2 * (r:ℝ)^2 / B^2) := by
  let Z (j : ℕ) (ω : Ω) := X i j ω - s i
  have iz : iIndepFun Z μ := (indep i).comp (γ := fun _ => ℝ)
    (fun _ x => x - s i) (fun _ => measurable_id.sub_const _)
  let c (_ : ℕ) : ℝ≥0 := (‖B - 0‖₊ / 2) ^ 2
  have subG : ∀ j ∈ range (r^6), HasSubgaussianMGF (Z j) (c j) μ := by
    intro j _
    have h := hasSubgaussianMGF_of_mem_Icc (meas i j).aemeasurable (ae_of_all μ (bd i j))
    rw [mean i j] at h
    exact h
  have h := HasSubgaussianMGF.sum_of_iIndepFun iz subG
  have pos : 0 < (r:ℝ)^6 := by positivity
  let t := 1/(r:ℝ)^2 * (r:ℝ)^6
  have ht : 0 ≤ t := by unfold t; positivity
  have hc : ((∑ j ∈ range (r^6), c j : ℝ≥0) : ℝ) = (r:ℝ)^6 * (B/2)^2 := by
    simp [c, abs_of_pos bp]
  refine le_trans (measureReal_mono ?_)
    ((measureReal_union_le _ _).trans
      ((add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)).trans ?_))
  · intro ω hw
    change 1/(r:ℝ)^2 < |average X r ω i - s i| at hw
    rw [average, div_sub' pos.ne', abs_div, abs_of_pos pos, lt_div_iff₀ pos] at hw
    have eq : ∑ j ∈ range (r^6), Z j ω =
        (∑ j ∈ range (r^6), X i j ω) - (r:ℝ)^6 * s i := by
      simp [Z, sum_sub_distrib]
    rw [← eq] at hw
    exact (lt_abs.mp hw).imp le_of_lt le_of_lt
  · rw [← two_mul, hc]
    apply le_of_eq
    congr 2
    unfold t
    field_simp

private lemma mean_exp_bound (B : ℝ) (bp : 0 < B) (r : ℕ) (hr : 0 < r) :
    Real.exp (-2 * (r:ℝ)^2 / B^2) ≤ B^2 / 2 * (1 / (r:ℝ)^2) := by
  let x := 2 * (r:ℝ)^2 / B^2
  have hx : 0 < x := by unfold x; positivity
  rw [neg_mul, neg_div, Real.exp_neg]
  refine (inv_anti₀ hx (by linarith only [Real.add_one_le_exp x])).trans_eq ?_
  unfold x
  field_simp

theorem means_control {Ω : Type*} [MeasurableSpace Ω] {D : Type} [Fintype D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i) :
    (∀ r : ℕ, 0 < r →
      μ.real {ω | ∃ i, 1/(r:ℝ)^2 < |average X r ω i - s i|} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop, ∀ i, |average X r ω i - s i| ≤ 1/(r:ℝ)^2 := by
  let bad (r : ℕ) := {ω | ∃ i, 1/(r:ℝ)^2 < |average X r ω i - s i|}
  have tail (r : ℕ) (hr : 0 < r) : μ.real (bad r) ≤
      2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2) := by
    let events (i : D) := {ω | 1/(r:ℝ)^2 < |average X r ω i - s i|}
    have sub : bad r ⊆ ⋃ i, events i := fun _ h => Set.mem_iUnion.mpr h
    refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le events).trans ?_)
    refine (sum_le_sum fun i _ => coordinate_tail μ X s B bp meas indep bd mean i r hr).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨tail, ?_⟩
  have hs : Summable fun r => (μ (bad r)).toReal := by
    have hp : Summable (fun r : ℕ => 1 / (r : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    apply Summable.of_norm_bounded_eventually_nat
      ((hp.mul_left (B^2/2)).mul_left (2 * (Fintype.card D : ℝ)))
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (tail r hr).trans (mul_le_mul_of_nonneg_left (mean_exp_bound B bp r hr) (by positivity))
  have ht : (∑' r, μ (bad r)) ≠ ⊤ := by
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs
    simp only [ENNReal.ofReal_toReal (measure_ne_top μ _)] at eq
    rw [← eq]
    exact ENNReal.ofReal_ne_top
  simpa [bad] using ae_eventually_notMem ht

end RMNetwork
