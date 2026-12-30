module

public import LocusQuartets.Defs

@[expose] public noncomputable section

namespace LocusQuartets

theorem proposals_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ proposals z k := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (sub_nonneg.mpr he) k)

theorem proposals_sum {z : ℝ} (hz : 0 ≤ z) : HasSum (proposals z) 1 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hq : 1 - Real.exp (-z) < 1 := sub_lt_self _ (Real.exp_pos _)
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr he) hq).mul_left (Real.exp (-z))
  rw [sub_sub_cancel, mul_inv_cancel₀ (Real.exp_pos _).ne'] at h
  exact h

theorem proposals_le_pow {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : proposals z k ≤ z ^ k := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hq : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
  unfold proposals
  exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr he) _) he).trans
    (pow_le_pow_left₀ (sub_nonneg.mpr he) hq _)

private theorem tail_majorant {z : ℝ} (hz : 0 ≤ z) (hsmall : z ≤ 1 / 32) (n : ℕ) :
    z ^ (n + 3) * ((n : ℝ) + 4) ^ 4 ≤ 256 * z ^ 3 * (1 / 2) ^ n := by
  induction n with
  | zero => norm_num; ring_nf; exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.succ_add, pow_succ, pow_succ (1 / 2 : ℝ)]
    calc
      _ ≤ z ^ (n + 3) * (1 / 32) * (2 * ((n : ℝ) + 4)) ^ 4 := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = z ^ (n + 3) * ((n : ℝ) + 4) ^ 4 * (1 / 2) := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by norm_num)

/-- The expected contribution of three or more proposals to a focal quartet,
allowing every copy choice to count separately. -/
theorem proposal_tail {z : ℝ} (hz : 0 ≤ z) (hsmall : z ≤ 1/32) (v : ℕ → ℝ)
    (hv : ∀ k : ℕ, |v k| ≤ (k+1 : ℝ)^4) :
    Summable (fun k => proposals z k * v k) ∧
      |(∑' k, proposals z k * v k) -
        (proposals z 0 * v 0 + proposals z 1 * v 1 + proposals z 2 * v 2)| ≤ 512*z^3 := by
  let f := fun k : ℕ => proposals z k * v k
  have hb (n : ℕ) : ‖f (n+3)‖ ≤ 256 * z^3 * (1/2)^n := by
    rw [Real.norm_eq_abs, show f (n+3) = _ from rfl, abs_mul,
      abs_of_nonneg (proposals_nonneg hz _)]
    refine le_trans (mul_le_mul (proposals_le_pow hz _) (hv (n+3))
      (abs_nonneg _) (pow_nonneg hz _)) ?_
    rw [show (↑(n + 3 : ℕ) + 1 : ℝ) = n + 4 by push_cast; ring]
    exact tail_majorant hz hsmall n
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (256 * z^3)
  have ht : Summable (fun n => f (n+3)) := hg.summable.of_norm_bounded hb
  have hf := (summable_nat_add_iff (f := f) 3).mp ht
  refine ⟨hf, ?_⟩
  change |(∑' k, f k) - (f 0 + f 1 + f 2)| ≤ _
  rw [← hf.sum_add_tsum_nat_add 3,
    show ∑ k ∈ Finset.range 3, f k = f 0 + f 1 + f 2 by
      simp [Finset.sum_range_succ], add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht.norm).trans
    ((ht.norm.tsum_le_tsum hb hg.summable).trans ?_)
  rw [hg.tsum_eq]
  norm_num
  linarith

/-- Density on `[0,H]` for each time before sorting, conditional on the count. -/
def proposalTimeDensity (r H t : ℝ) : ℝ :=
  r * Real.exp (r*t) / (Real.exp (r*H) - 1)

theorem proposalTimeDensity_pos {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (t : ℝ) :
    0 < proposalTimeDensity r H t := by
  exact div_pos (mul_pos hr (Real.exp_pos _))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH)))

theorem proposalTimeDensity_integral {r H : ℝ} (hr : 0 < r) (hH : 0 < H) :
    (∫ t in (0:ℝ)..H, proposalTimeDensity r H t) = 1 := by
  unfold proposalTimeDensity
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := Real.exp), integral_exp,
    mul_zero, Real.exp_zero, div_self]
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH))).ne'

private theorem proposal_step {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (t : ℝ) :
    (1 - Real.exp (-(r*H))) * proposalTimeDensity r H t =
      r * Real.exp (-(r*(H-t))) := by
  have hd := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH))).ne'
  rw [proposalTimeDensity, Real.exp_neg, show -(r*(H-t)) = r*t - r*H by ring, Real.exp_sub]
  field_simp

/-- The ordered times density, including the count probability, is the product
of exponential holding time densities with the last survival probability.
Here `x 0 = 0` and the times are `x 1, …, x k`. -/
theorem proposal_factorization {r H : ℝ} (hr : 0 < r) (hH : 0 < H)
    (x : ℕ → ℝ) (hx : x 0 = 0) (k : ℕ) :
    proposals (r*H) k * (k.factorial : ℝ) *
        (∏ j ∈ Finset.range k, proposalTimeDensity r H (x (j+1))) =
      (∏ j ∈ Finset.range k, r*(j+1 : ℝ) * Real.exp (-(r*(j+1 : ℝ)*(x (j+1)-x j)))) *
        Real.exp (-(r*(k+1 : ℝ)*(H-x k))) := by
  induction k with
  | zero => simp [hx, proposals]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    calc
      _ = (proposals (r*H) k * (k.factorial : ℝ) *
            (∏ j ∈ Finset.range k, proposalTimeDensity r H (x (j+1)))) *
          (k+1 : ℝ) * ((1 - Real.exp (-(r*H))) * proposalTimeDensity r H (x (k+1))) := by
          simp only [proposals, pow_succ]
          ring
      _ = _ := by
          rw [ih, proposal_step hr hH]
          have e : Real.exp (-(r*(k+1 : ℝ)*(H - x k))) * Real.exp (-(r*(H - x (k+1)))) =
              Real.exp (-(r*(k+1 : ℝ)*(x (k+1)-x k))) *
                Real.exp (-(r*((k+1 : ℝ)+1)*(H-x (k+1)))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          linear_combination r * ((k:ℝ)+1) *
            (∏ j ∈ Finset.range k, r*(j+1 : ℝ) * Real.exp (-(r*(j+1 : ℝ)*(x (j+1)-x j)))) * e

end LocusQuartets
