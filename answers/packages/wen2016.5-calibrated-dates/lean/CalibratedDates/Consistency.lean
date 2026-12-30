module

public import CalibratedDates.Enclose

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

variable {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

theorem shrinking_risk (J : Type*) [Fintype J]
    (hv : ∀ n, 0 < scale (u n)) (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => shrinking (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk J (u n) (shrinking (u n))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (scale (u n))) atTop (𝓝 0) := by simpa using hu.sqrt
  refine ⟨by simpa [shrinking] using hs.sqrt, ?_⟩
  have hs' : Tendsto (fun n => Real.sqrt (scale (u n))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => Real.sqrt_pos.mpr (hv n)⟩
  have he (n : ℕ) : -2 * (shrinking (u n))^2 / scale (u n) = -2 * (Real.sqrt (scale (u n)))⁻¹ := by
    have hp := hv n
    have hp' := Real.sqrt_pos.mpr hp
    rw [shrinking, Real.sq_sqrt hp'.le]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  have hlim := Real.tendsto_exp_atBot.comp
    (hs'.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num))
  simp only [risk, he]
  simpa only [Function.comp_def, Pi.inv_apply, mul_zero] using
    hlim.const_mul (4 * (Fintype.card J : ℝ))

theorem consistent [Fintype J] {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    (ν : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ∀ n, K n → B n → A)
    (sample : ∀ n, Sampling (ν n) (u n) (Z n) S f μ ρ)
    (z : J) (hz : μ (f z) = 0) (hv : ∃ k : ℕ, 0 < μ (f z ∘ S^[k]))
    (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (ν n).real {x | ¬ Localized (estimate (u n) (Z n) S f x)
      (shrinking (u n)) ρ (ideal μ f) z δ}) atTop (𝓝 0) := by
  obtain ⟨hr,hlim⟩ := shrinking_risk J (fun n => scale_positive (sample n)) hu
  let b := mean ρ S μ f (z,true)
  have hb : 0 < b := (learn_rate (sample 0).rate (sample 0).valid ((sample 0).test z) hz hv).1
  have hρ : 0 < 1-ρ := sub_pos.mpr (sample 0).rate.2
  have h₁ : 4 * (0 : ℝ) < δ*b := by simp [mul_pos hd hb]
  have h₂ : 4 * (0 : ℝ)*(1+b) < (1-ρ)*b*δ := by simpa using mul_pos (mul_pos hρ hb) hd
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [(hr.const_mul 4).eventually_lt_const h₁,
    ((hr.const_mul 4).mul_const (1+b)).eventually_lt_const h₂] with n hn hn'
  refine (measureReal_mono ?_).trans (uniform_error (sample n) _ (Real.sqrt_nonneg _))
  exact fun _ hfail ha => hfail (localized (sample n).rate hb hn hn'
    (enclosure (sample n).rate (sample n).valid (sample n).test z hz ha))

end CalibratedDates
