module

public import BlobQueries.CFDecoder
public import BlobQueries.Capped
public import BlobQueries.Concentration
public import Mathlib.Data.List.Basic

@[expose] public section

noncomputable section

namespace BlobQueries

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Complete adaptive reconstruction from shared bounded observations. Only
the fixed exact execution's trace enters the probability bound. -/
theorem cf_reconstruction_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (margin error threshold : ℝ) (herror : 0 ≤ error)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hlow : 2 * error ≤ threshold) (hhigh : threshold + 2 * error ≤ margin)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF threshold (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (6 * ((evalOracle (fun q => exactCF (trueCF q)) program).queries.length : ℝ)) *
        Real.exp (-2 * (M : ℝ) * error ^ 2) := by
  classical
  let trace := (evalOracle (fun q => exactCF (trueCF q)) program).queries
  let bad : Set Ω := {ω | ∃ i : Fin trace.length, ∃ j : Fin 3,
    error ≤ |empiricalCF X ω (trace.get i) j - trueCF (trace.get i) j|}
  have hsubset : {ω | (evalOracle
      (fun q => thresholdCF threshold (empiricalCF X ω q)) program).value ≠
      (evalOracle (fun q => exactCF (trueCF q)) program).value} ⊆ bad := by
    intro ω hbad
    by_contra hnone
    have herr : ∀ q ∈ trace, ∀ j,
        |empiricalCF X ω q j - trueCF q j| < error := by
      exact (List.forall_mem_iff_get (l := trace)
        (p := fun q => ∀ j : Fin 3, |empiricalCF X ω q j - trueCF q j| < error)).mpr
          (fun i j => lt_of_not_ge (fun h => hnone ⟨i, j, h⟩))
    have heq : evalOracle (fun q => thresholdCF threshold (empiricalCF X ω q)) program =
        evalOracle (fun q => exactCF (trueCF q)) program := by
      apply evalOracle_replay
      intro q hq
      exact thresholdCF_stable (trueCF q) (empiricalCF X ω q) margin error threshold
        (hsep q hq) (herr q hq) hlow hhigh
    exact hbad (congrArg OracleRun.value heq)
  have htail := cf_uniform_concentration (Q := Fin trace.length) hM
    (fun i => X (trace.get i)) (fun i => trueCF (trace.get i))
    (fun i => hindep (trace.get i)) (fun i => hmeas (trace.get i))
    (fun i => hbounded (trace.get i)) (fun i => hmean (trace.get i)) herror
  have htail' : μ.real bad ≤ (6 * (trace.length : ℝ)) *
      Real.exp (-2 * (M : ℝ) * error ^ 2) := by
    simpa only [bad, empiricalCF, Fintype.card_fin] using htail
  exact (measureReal_mono hsubset).trans htail'

/-- With at most `14 n²` exact-trace calls and CF gap `margin`, empirical
reconstruction fails with probability at most `84 n² exp(-M margin²/8)`. -/
theorem cf_reconstruction_quadratic_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  have h := cf_reconstruction_failure_bound hM program trueCF X
    margin (margin / 4) (margin / 2) (by linarith) hsep (by linarith) (by linarith)
    hindep hmeas hbounded hmean
  have hexponent : -2 * (M : ℝ) * (margin / 4) ^ 2 = -(M : ℝ) * margin ^ 2 / 8 := by
    ring
  rw [hexponent] at h
  have hlen : ((evalOracle (fun q => exactCF (trueCF q)) program).queries.length : ℝ) ≤
      ((14 * n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hqueries
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlen
  have hcoef : 6 * ((evalOracle (fun q => exactCF (trueCF q)) program).queries.length : ℝ) ≤
      84 * (n : ℝ) ^ 2 := by linarith
  exact h.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)

/-- Capping the empirical execution gives a deterministic quadratic request
bound, while the same failure bound controls both a wrong answer and exhaustion
of the cap. No condition is imposed on traces reached after empirical errors. -/
theorem cf_capped_reconstruction_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    (∀ ω, (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).queries.length ≤ 14 * n ^ 2) ∧
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).value ≠
        some (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  constructor
  · intro ω
    exact limitProgram_queries _ _ _
  · have hexact := limitProgram_exact (fun q => exactCF (trueCF q))
      (14 * n ^ 2) program hqueries
    have hsepCap : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q))
        (limitProgram (14 * n ^ 2) program)).queries,
        CFSeparated margin (trueCF q) := by
      simpa only [hexact] using hsep
    have h := cf_reconstruction_quadratic_failure_bound hM
      (limitProgram (14 * n ^ 2) program) trueCF X n margin hmargin
      (limitProgram_queries _ _ _) hsepCap hindep hmeas hbounded hmean
    simpa only [hexact] using h

end BlobQueries
