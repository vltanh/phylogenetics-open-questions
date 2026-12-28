module

public import AggregateSplits.Shift

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

omit [DecidableEq E]

theorem centered_bound (μ : E → ℝ) (g : (E → ℝ) → ℝ) (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ 1) :
    |(∫ z, g (fun e => z e + μ e) ∂gaussianScores E) - (∫ z, g z ∂gaussianScores E)| ≤
      Real.sqrt (Real.exp (∑ i, (μ i)^2) - 1) := by
  let ν := gaussianScores E
  let L := likelihood μ
  let X := fun z => (L z - 1) * g z
  have hi : MemLp L 2 ν := likelihood_Lp μ
  have hg' : ∀ᵐ z ∂ν, ‖g z‖ ≤ 1 := ae_of_all _ fun z => by simpa using hb z
  have hgi : Integrable g ν := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable hg'
  have hlg : Integrable (fun z => L z * g z) ν :=
    (hi.integrable (by norm_num)).mul_bdd hg.aestronglyMeasurable hg'
  have he : (∫ z, g (fun e => z e + μ e) ∂ν) - (∫ z, g z ∂ν) = (∫ z, X z ∂ν) := by
    rw [shift_integral μ g hg, ← integral_sub hlg hgi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [X]
    ring
  have hx : ∀ z, (X z)^2 ≤ (L z - 1)^2 := by
    intro z
    unfold X
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  have hl : Integrable (fun z => (L z - 1)^2) ν := (hi.sub (memLp_const 1)).integrable_sq
  have hX : MemLp X 2 ν := by
    have hm : Measurable X := by unfold X L; fun_prop
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact hl.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx z)
  have hv := variance_nonneg X ν
  rw [variance_eq_sub hX] at hv
  rw [he, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ((sub_nonneg.mp hv).trans
    ((integral_mono (f := X^2) hX.integrable_sq hl hx).trans_eq ?_))
  rw [offset_square hi, variance_eq_sub hi]
  simp only [L, ν, Pi.pow_apply, likelihood_mean, likelihood_second]
  ring

theorem shift_bound {E : Type*} [Fintype E]
    (μ : E → ℝ) (test : (E → ℝ) → ℝ) (hmeas : Measurable test)
    (hvalues : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |(∫ z, test (fun e => z e + μ e) ∂gaussianScores E) -
      (∫ z, test z ∂gaussianScores E)| ≤
      Real.sqrt (Real.exp (∑ i, (μ i)^2) - 1) / 2 := by
  let f := fun (z : E → ℝ) i => z i + μ i
  have hf : Measurable (f : (E → ℝ) → (E → ℝ)) := by unfold f; fun_prop
  have hi (g : (E → ℝ) → (E → ℝ)) (hg : Measurable g) :
      Integrable (fun z => 2 * test (g z)) (gaussianScores E) := by
    apply Integrable.const_mul
    refine (integrable_const (1:ℝ)).mono' (hmeas.comp hg).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hvalues _).1]
      exact (hvalues _).2
  have ht : Integrable (fun z => 2 * test z) (gaussianScores E) := hi id measurable_id
  have h := centered_bound μ (fun z => 2*test z - 1) (by fun_prop) (fun z => by
    rw [abs_le]
    constructor <;> linarith [(hvalues z).1, (hvalues z).2])
  rw [integral_sub (hi f hf) (integrable_const _), integral_sub ht (integrable_const _),
    sub_sub_sub_cancel_right, integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact (le_div_iff₀ (by norm_num)).mpr ((mul_comm _ _).trans_le h)

theorem common_shift_bound {E : Type*} [Fintype E]
    (τ : ℝ) (test : (E → ℝ) → ℝ) (hmeas : Measurable test)
    (hvalues : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |(∫ z, test (fun e => z e + τ) ∂(gaussianScores E)) -
      (∫ z, test z ∂(gaussianScores E))| ≤
      Real.sqrt (Real.exp ((Fintype.card E : ℝ) * τ^2) - 1) := by
  have h := shift_bound (fun _ => τ) test hmeas hvalues
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  exact h.trans (half_le_self (Real.sqrt_nonneg _))

end AggregateSplits
