module

public import NetworkPrecision.Scores

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {z y d : ℝ} {s : ℕ}

lemma exponential_series (a : ℝ) : HasSum (fun k : ℕ => a^k / (k.factorial : ℝ)) (exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

lemma binary_factorial (k : ℕ) : 2^k ≤ 2*k.factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      rw [pow_succ, Nat.factorial_succ (k+1)]
      exact (Nat.mul_le_mul_right _ ih).trans (by
        have a := Nat.mul_le_mul_right (k+1).factorial (show 2 ≤ k+1+1 by omega)
        linarith)

lemma accept_range {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    accept a k ∈ Set.Icc (0:ℝ) 1 := by
  have h := ha.1
  constructor
  · unfold accept
    positivity
  · apply (div_le_one (by positivity)).mpr
    have k₁ := pow_le_pow_left₀ (a := 2*a) (b := 2) (by positivity) (by linarith [ha.2]) k
    exact k₁.trans (by exact_mod_cast binary_factorial k)

lemma trial_law (a : ℝ) (k : ℕ) : proposal k * accept a k = (a^k / (k.factorial : ℝ)) / 4 := by
  unfold proposal accept
  rw [pow_succ, mul_pow]
  field_simp
  ring

/-- `thm:proposal` A rational rejection step produces Poisson counts with constant acceptance. -/
theorem Proof.poisson_rejection (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∀ k, accept a k ∈ Set.Icc (0:ℝ) 1) ∧
    HasSum (fun k => proposal k * accept a k) (exp a / 4) ∧
    1/4 ≤ exp a / 4 ∧
    ∀ k, proposal k * accept a k / (exp a / 4) = pois a k := by
  refine ⟨accept_range ha, ?_, by linarith [Real.one_le_exp ha.1], ?_⟩
  · simp_rw [trial_law]
    exact (exponential_series a).div_const _
  · intro k
    rw [trial_law, pois, exp_neg]
    field_simp

/-- `lem:thinning` Thinning a Poisson count gives the no-merge probability. -/
theorem Proof.poisson_survival (a b : ℝ) :
    HasSum (fun k => pois a k * (1-b)^k) (exp (-(a*b))) := by
  have j := (exponential_series (a*(1-b))).mul_left (exp (-a))
  rw [← exp_add, show -a + a*(1-b) = -(a*b) by ring] at j
  convert j using 1
  ext k
  rw [pois, mul_pow]
  ring

/-- `lem:split` Binomially placing a block of ticks in time gives independent Poisson counts. -/
theorem Proof.poisson_split (a b : ℝ) (i j : ℕ) :
    pois a (i+j) * (((i+j).choose j : ℝ) * (1-b)^i * b^j) =
      pois (a*(1-b)) i * pois (a*b) j := by
  have h : ((i+j).choose j : ℝ) * i.factorial * j.factorial = ((i+j).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  unfold pois
  rw [show -a = -(a*(1-b)) + -(a*b) by ring, exp_add, mul_pow, mul_pow, pow_add]
  field_simp
  rw [← h]
  ring

/-- `thm:timeout` A deterministic runtime cutoff gives a concentration bound through its tail. -/
theorem Proof.timeout_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g cost : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (bg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1)
    (mc : Integrable cost μ) (bc : ∀ w, 0 ≤ cost w)
    (B : ℝ) (hB : 0 < B) (agrees : ∀ w, cost w ≤ B → f w = g w)
    (s : ℕ) (hs : 0 < s) (d : ℝ) (hd : 0 < d) :
    cappedRisk μ g s (∫ w, f w ∂μ) (d + (∫ w, cost w ∂μ) / B) ≤
      2 * exp (-((s:ℝ) * (2*d^2))) := by
  have fa := Integrable.of_mem_Icc _ _ hf.aemeasurable (ae_of_all μ bf)
  have ga := Integrable.of_mem_Icc _ _ hg.aemeasurable (ae_of_all μ bg)
  have gap : |(∫ w, g w ∂μ) - ∫ w, f w ∂μ| ≤ (∫ w, cost w ∂μ) / B := by
    rw [← integral_sub ga fa, ← integral_div]
    apply abs_integral_le_integral_abs.trans
    refine integral_mono (ga.sub fa).abs (mc.div_const B) ?_
    intro w
    change |g w - f w| ≤ cost w / B
    by_cases h : cost w ≤ B
    · rw [agrees w h,sub_self,abs_zero]
      exact div_nonneg (bc w) hB.le
    · have k := one_le_div hB |>.mpr (le_of_not_ge h)
      exact le_trans (abs_sub_le_iff.mpr
        ⟨by linarith [(bg w).2, (bf w).1], by linarith [(bf w).2, (bg w).1]⟩) k
  apply le_trans _ (additive_exp μ hg bg (s := s) (by positivity) hd)
  refine measureReal_mono ?_
  intro w hw
  change d < |(∑ j, g (w j)) / (s:ℝ) - ∫ w, g w ∂μ|
  apply lt_of_not_ge
  intro h
  exact not_lt_of_ge ((abs_sub_le _ _ _).trans (add_le_add h gap)) hw

end
end NetworkPrecision
