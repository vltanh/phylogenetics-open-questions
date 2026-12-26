module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma pool_mgf {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin K → Ω → ℝ} {c : ℝ≥0}
    (rows : ∀ k, HasSubgaussianMGF (Y k) c μ) :
    HasSubgaussianMGF (fun ω => ∑ k, Y k ω) ((K:ℝ≥0)^2 * c) μ := by
  have partialSum (s : Finset (Fin K)) :
      HasSubgaussianMGF (fun ω => ∑ k ∈ s, Y k ω) ((s.card * c.sqrt)^2) μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hs ih =>
      have hg := (rows k).add ih
      simp only [NNReal.sqrt_sq] at hg
      simp only [sum_insert hs, card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rwa [add_comm c.sqrt] at hg
  simpa [mul_pow] using partialSum univ

theorem matching_vote {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N) (hK : 0 < K)
    (X : Fin K → Fin N → Ω → ℝ) (hm : ∀ k i, Measurable (X k i))
    (hi : ∀ k, iIndepFun (X k) μ)
    (hb : ∀ k i ω, X k i ω ∈ Set.Icc (0:ℝ) 1)
    (p : ℝ) (hp : ∀ k i, ∫ ω, X k i ω ∂μ ≤ p) (h : p < 1/2) :
    μ.real {ω | (K:ℝ)*N / 2 ≤ ∑ k, ∑ i, X k i ω} ≤
      Real.exp (-2 * (N:ℝ) * (1/2-p)^2) := by
  let Z (k : Fin K) (i : Fin N) (ω : Ω) := X k i ω - ∫ a, X k i a ∂μ
  let Y (k : Fin K) (ω : Ω) := ∑ i, Z k i ω
  have rows (k : Fin K) : HasSubgaussianMGF (Y k) ((N:ℝ≥0)*(1/2)^2) μ := by
    have iz : iIndepFun (Z k) μ := (hi k).comp (γ := fun _ => ℝ)
      (fun i x => x - ∫ a, X k i a ∂μ) (fun _ => measurable_id.sub_const _)
    let c (_ : Fin N) : ℝ≥0 := (‖(1:ℝ) - 0‖₊ / 2) ^ 2
    have subG : ∀ i ∈ univ, HasSubgaussianMGF (Z k i) (c i) μ :=
      fun i _ => hasSubgaussianMGF_of_mem_Icc (hm k i).aemeasurable (ae_of_all μ (hb k i))
    have hg := HasSubgaussianMGF.sum_of_iIndepFun iz subG
    have eq : (∑ i, c i) = (N:ℝ≥0) * (1/2)^2 := by simp [c]
    rw [eq] at hg
    exact hg
  have ht : 0 ≤ (K:ℝ)*N*(1/2-p) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h.le)
  refine (measureReal_mono ?_).trans (((pool_mgf rows).measure_ge_le ht).trans_eq ?_)
  · intro ω hω
    have mean : (∑ k, ∑ i, ∫ a, X k i a ∂μ) ≤ (K:ℝ)*N*p := by
      calc
        _ ≤ ∑ _k : Fin K, ∑ _i : Fin N, p :=
          sum_le_sum fun k _ => sum_le_sum fun i _ => hp k i
        _ = _ := by simp [mul_assoc]
    change (K:ℝ)*N / 2 ≤ ∑ k, ∑ i, X k i ω at hω
    change (K:ℝ)*N*(1/2-p) ≤ ∑ k, Y k ω
    simp only [Y, Z, sum_sub_distrib]
    linarith only [mean,hω]
  · congr 1
    push_cast
    field_simp

end PairedMetricRooting
