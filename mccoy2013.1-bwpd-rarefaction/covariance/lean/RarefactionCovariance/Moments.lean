import RarefactionCovariance.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace RarefactionCovariance
open Finset Rarefaction

private theorem sampleMean_sum {α ι : Type*} (U : Finset α) (m : ℕ)
    (I : Finset ι) (F : ι → Finset α → ℝ) :
    sampleMean U m (fun S => ∑ i ∈ I, F i S) =
      ∑ i ∈ I, sampleMean U m (F i) := by
  unfold sampleMean
  rw [sum_comm, sum_div]

private theorem sampleMean_mul {α : Type*} (U : Finset α) (m : ℕ)
    (c : ℝ) (F : Finset α → ℝ) :
    sampleMean U m (fun S => c * F S) = c * sampleMean U m F := by
  unfold sampleMean
  rw [← mul_sum, mul_div_assoc]

/-- Exact second mixed moment of two edge-additive scores on one laminar family. -/
theorem expected_product {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleMean U m (fun S => diversity edges A length f S * diversity edges A length g S) =
      ∑ e ∈ edges, ∑ d ∈ edges,
        length e * length d * pairMoment U (A e) (A d) m (f e) (g d) := by
  calc
    _ = sampleMean U m (fun S => ∑ e ∈ edges, ∑ d ∈ edges,
        (length e * length d) * (f e (S ∩ A e).card * g d (S ∩ A d).card)) := by
      congr 1
      funext S
      unfold diversity
      rw [sum_mul]
      apply sum_congr rfl
      intro e he
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ = _ := by
      rw [sampleMean_sum]
      apply sum_congr rfl
      intro e he
      rw [sampleMean_sum]
      apply sum_congr rfl
      intro d hd
      rw [sampleMean_mul, sampleMean_pair U (A e) (A d) (hA e he) (hA d hd)
        (hL e he d hd)]

/-- Exact covariance includes all edge dependence; no independence approximation occurs. -/
theorem exact_covariance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleCov U m (diversity edges A length f) (diversity edges A length g) =
      covarianceFormula U m edges A length f g := by
  unfold sampleCov
  rw [expected_product U m edges A hA hL,
    sampleMean_diversity U m edges A hA length f,
    sampleMean_diversity U m edges A hA length g]
  simp only [covarianceFormula, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro e he
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  ring

/-- The requested variance, for every real balance exponent with the explicit endpoint convention. -/
theorem exact_bwpd_variance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (θ : ℝ) :
    sampleVar U m (bwpd edges A length θ m) =
      covarianceFormula U m edges A length
        (fun _ => balanceWeight θ m) (fun _ => balanceWeight θ m) := by
  exact exact_covariance U m edges A hA hL length
    (fun _ => balanceWeight θ m) (fun _ => balanceWeight θ m)

/-- Variance is the actual mean squared deviation when the sample space is nonempty. -/
theorem sampleVar_centered {α : Type*} (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (F : Finset α → ℝ) :
    sampleVar U m F = sampleMean U m (fun S => (F S - sampleMean U m F)^2) := by
  have hden : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  let μ := sampleMean U m F
  have hs : (∑ S ∈ U.powersetCard m, (F S-μ)^2) =
      (∑ S ∈ U.powersetCard m, F S * F S) -
        (2*μ) * (∑ S ∈ U.powersetCard m, F S) + (U.card.choose m : ℝ)*μ^2 := by
    calc
      _ = ∑ S ∈ U.powersetCard m, (F S * F S - (2*μ)*F S + μ^2) := by
        apply sum_congr rfl
        intro S hS
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
          sum_const, card_powersetCard, nsmul_eq_mul]
  change sampleVar U m F = (∑ S ∈ U.powersetCard m, (F S-μ)^2) / (U.card.choose m : ℝ)
  rw [hs]
  dsimp [sampleVar, sampleCov, μ, sampleMean]
  field_simp [hden]
  ring

/-- Exact variance can certify a conditional rarefaction tail without Monte Carlo. -/
theorem rarefaction_chebyshev {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : m ≤ U.card) (F : Finset α → ℝ)
    (t : ℝ) (ht : 0 < t) :
    (((U.powersetCard m).filter
        (fun S => t ≤ |F S - sampleMean U m F|)).card : ℝ) /
        (U.card.choose m : ℝ) ≤ sampleVar U m F / t^2 := by
  have hs :
      (((U.powersetCard m).filter
        (fun S => t ≤ |F S - sampleMean U m F|)).card : ℝ) * t^2 ≤
      ∑ S ∈ U.powersetCard m, (F S - sampleMean U m F)^2 := by
    calc
      _ = ∑ S ∈ U.powersetCard m,
          if t ≤ |F S - sampleMean U m F| then t^2 else 0 := by
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro S hS
        split_ifs with h
        · exact sq_le_sq.mpr (by simpa only [abs_of_pos ht] using h)
        · exact sq_nonneg _
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [sampleVar_centered U m hm F]
  unfold sampleMean
  simpa only [div_mul_eq_mul_div] using
    div_le_div_of_nonneg_right hs (show 0 ≤ (U.card.choose m : ℝ) by positivity)

end RarefactionCovariance
