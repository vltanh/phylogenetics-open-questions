module

public import LongIndelLength.Model

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

open Filter
open scoped Topology

/-- The squared-jump bound at one attempted length, including starts in a flank. -/
theorem start_budget {I : Type*} [Fintype I] (N L k : ℕ) (ν : ℝ)
    (hν : 0 ≤ ν) (rate : I → ℝ) (jump : I → ℕ)
    (hr : ∀ i, rate i ≤ ν)
    (hj : ∀ i, jump i ≤ min k L)
    (hcount : (∑ i, jump i) ≤ N*k) :
    (∑ i, rate i * (jump i : ℝ)^2) ≤ N * ((min k L : ℕ) * ((k : ℝ)*ν)) := by
  calc
    _ ≤ ∑ i, (min k L : ℕ) * ν * (jump i : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [pow_two, ← mul_assoc, mul_comm _ ν]
      gcongr
      · exact hr i
      · exact hj i
    _ = (min k L : ℕ) * ν * ((∑ i, jump i : ℕ) : ℝ) := by rw [← mul_sum, Nat.cast_sum]
    _ ≤ (min k L : ℕ) * ν * ((N*k : ℕ) : ℝ) := by gcongr
    _ = _ := by push_cast; ring

/-- Finite integrated first hazard suffices for every truncated second-moment budget. -/
theorem truncated_summable (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k) (L : ℕ) :
    Summable (fun k : ℕ => (min k L : ℕ) * ((k : ℝ) * ν k)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (h.mul_left (L : ℝ))
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hν _))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right k L)
      (mul_nonneg (Nat.cast_nonneg _) (hν _))

/-- The normalized squared-jump budget tends to zero even for an infinite second moment. -/
theorem truncated_vanishes (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k) :
    Tendsto (fun L : ℕ => truncatedSecond ν L / L) atTop (𝓝 0) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := (atTop : Filter ℕ))
    (f := fun L k : ℕ => (min k L : ℕ) * ((k : ℝ) * ν k) / L)
    (g := fun _ => (0 : ℝ)) h
  have hf (k : ℕ) : Tendsto (fun L : ℕ => (min k L : ℕ) * ((k : ℝ) * ν k) / L)
      atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (k : ℝ) * (k * ν k))).div_atTop
      tendsto_natCast_atTop_atTop |>.congr'
    filter_upwards [eventually_ge_atTop k] with L hL
    simp [min_eq_left hL]
  have hb : ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, ‖(min k L : ℕ) * ((k : ℝ) * ν k) / L‖ ≤ k * ν k := by
    filter_upwards [eventually_gt_atTop 0] with L hL k
    have hk : 0 ≤ k * ν k := mul_nonneg (Nat.cast_nonneg _) (hν _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity : 0 < (L : ℝ)), mul_comm _ (k * ν k)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right k L) hk
  simpa only [tsum_zero, tsum_div_const, truncatedSecond] using hlim hf hb

/-- Consistency from the integrated rate profile when the lower-tail estimate uses truncation. -/
theorem first_moment_consistency (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k)
    (H ε : ℝ) (risk : ℕ → ℝ)
    (hr : ∀ L : ℕ, 0 < L → 0 ≤ risk L ∧
      risk L ≤ secondMomentFailure H (truncatedSecond ν L) L ε) :
    Tendsto risk atTop (𝓝 0) := by
  have ht := (truncated_vanishes ν hν h).const_mul (Real.exp (2*H) / ε^2)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · exact (eventually_gt_atTop 0).mono (fun L hL => (hr L hL).1)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    apply (hr L hL).2.trans_eq
    unfold secondMomentFailure
    ring

/-- Vanishing upper-tail bound with positive limiting slack and finite insertion exposure. -/
theorem insertion_first_moment (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k)
    (σ b₁ : ℝ) (hgap : (1+σ)*b₁ < σ) :
    (∀ᶠ L : ℕ in atTop, 0 < σ*L - ((1+σ)*L+1)*b₁) ∧
    Tendsto (fun L : ℕ => ((1+σ)*L+1)*truncatedSecond ν L /
      (σ*L - ((1+σ)*L+1)*b₁)^2) atTop (𝓝 0) := by
  have ha : Tendsto (fun L : ℕ => 1+σ + 1/(L:ℝ)) atTop (𝓝 (1+σ)) := by
    simpa using (tendsto_const_nhds (x := 1+σ)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hb := (tendsto_const_nhds (x := σ)).sub (ha.mul_const b₁)
  have hp : 0 < σ-(1+σ)*b₁ := sub_pos.mpr hgap
  constructor
  · filter_upwards [eventually_gt_atTop 0, hb.eventually (lt_mem_nhds hp)] with L hL hh
    have hpL : 0 < (L:ℝ) := by positivity
    have he : σ * L - ((1+σ)*L+1)*b₁ = (σ - (1+σ+1/(L:ℝ))*b₁) * L := by
      field_simp
    rw [he]
    exact mul_pos hh hpL
  · have ht := (ha.mul (truncated_vanishes ν hν h)).div (hb.pow 2) (by positivity)
    rw [mul_zero, zero_div] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [Pi.div_apply]
    have he : 1+σ+1/(L:ℝ) = ((1+σ)*L+1)/L := by field_simp
    rw [he, show σ - ((1+σ)*L+1)/L*b₁ = (σ*L-((1+σ)*L+1)*b₁)/L by field_simp]
    field_simp

end LongIndelLengthProof
