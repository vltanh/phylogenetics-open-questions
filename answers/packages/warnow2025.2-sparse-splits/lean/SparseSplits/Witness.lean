module
public import SparseSplits.Discrete
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory
open scoped NNReal SparseSplits

theorem witnessTail {Ω : Type*} [MeasurableSpace Ω] {n m b : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Call n)
    (meas : ∀ j, Measurable (X j)) (indep : iIndepFun X μ)
    (rivals : Finset (Candidate n)) (γ : ℝ) (hm : 0 < m)
    (separation : ∀ N ∈ rivals, ∀ j,
      γ ≤ μ.real {ω | ¬∃ s, N.2.displays s ∧ agrees (X j ω) s})
    (room : 2 * (b:ℝ) < (m:ℝ)*γ) :
    μ.real {ω | ∃ N ∈ rivals, (misses N (fun j => X j ω)).card ≤ 2*b} ≤
      (rivals.card:ℝ) * Real.exp (-2 * ((m:ℝ)*γ - 2*b)^2 / m) := by
  let event (N : Candidate n) := {ω | (misses N (fun j => X j ω)).card ≤ 2*b}
  have sub : {ω | ∃ N ∈ rivals, (misses N (fun j => X j ω)).card ≤ 2*b} ⊆
      ⋃ N ∈ rivals, event N := by
    rintro ω ⟨N,hN,h⟩
    exact Set.mem_iUnion₂.mpr ⟨N,hN,h⟩
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le rivals event).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro N hN
  let bad := {x : Call n | ¬∃ s, N.2.displays s ∧ agrees x s}
  let Y (j : Fin m) (ω : Ω) : ℝ := if X j ω ∈ bad then 1 else 0
  let p (j : Fin m) := μ.real (X j ⁻¹' bad)
  have hmBad : MeasurableSet bad := trivial
  have mean (j : Fin m) : ∫ ω, Y j ω ∂μ = p j := by
    simpa [Y, p, Set.indicator] using
      (integral_indicator_one (μ := μ) ((meas j) hmBad))
  let Z (j : Fin m) (ω : Ω) := Y j ω - p j
  have iz : iIndepFun Z μ := indep.comp (γ := fun _ => ℝ)
    (fun j x => (if x ∈ bad then 1 else 0) - p j) (fun _ _ _ => trivial)
  let c (_ : Fin m) : ℝ≥0 := (‖(1:ℝ) - 0‖₊ / 2) ^ 2
  have subG : ∀ j ∈ univ, HasSubgaussianMGF (Z j) (c j) μ := by
    intro j _
    have ymeas : Measurable (Y j) := measurable_const.ite ((meas j) hmBad) measurable_const
    have ybd (ω : Ω) : Y j ω ∈ Set.Icc (0:ℝ) 1 := by
      unfold Y
      split <;> simp
    have h := hasSubgaussianMGF_of_mem_Icc ymeas.aemeasurable (ae_of_all μ ybd)
    rw [mean j] at h
    exact h
  have hg := HasSubgaussianMGF.sum_of_iIndepFun iz subG
  have ht : 0 ≤ (m:ℝ)*γ - 2*b := sub_nonneg.mpr room.le
  refine (measureReal_mono ?_).trans ((hg.neg.measure_ge_le ht).trans ?_)
  · intro ω hω
    have card : (∑ j, Y j ω) ≤ 2 * (b:ℝ) := by
      simp only [Y, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hn : (misses N (fun j => X j ω)).card ≤ 2*b := hω
      exact_mod_cast hn
    have hp : (m:ℝ)*γ ≤ ∑ j, p j := by
      calc
        _ = ∑ _j : Fin m, γ := by simp
        _ ≤ _ := sum_le_sum fun j _ => separation N hN j
    change (m:ℝ)*γ - 2*b ≤ -(∑ j, Z j ω)
    simp only [Z, sum_sub_distrib]
    linarith only [card,hp]
  · have hc : ((∑ j, c j : ℝ≥0) : ℝ) = (m:ℝ) * (1/2)^2 := by simp [c]
    rw [hc]
    apply le_of_eq
    congr 1
    field_simp

end SparseSplits
