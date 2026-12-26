module
public import BOne.PDAFringes
public import BOne.YuleLimit

public noncomputable section
open scoped BigOperators
open Finset Filter
namespace BOne

theorem cat_succ_mul (n : ℕ) :
    (n+2) * cat (n+1) = 2 * (2*n+1) * cat n := by
  simp only [cat_eq]
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n+1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
  convert h using 1 <;> ring

private def scaledCatalan (n : ℕ) : ℝ := (cat n : ℝ) / 4^n

private theorem scaledCatalan_nonneg (n : ℕ) : 0 ≤ scaledCatalan n := by
  unfold scaledCatalan
  positivity

private theorem scaledCatalan_step (n : ℕ) :
    2*((n : ℝ)+2)*scaledCatalan (n+1) = (2*n+1)*scaledCatalan n := by
  have h : ((n : ℝ)+2) * (cat (n+1) : ℝ) = 2*(2*n+1)*(cat n : ℝ) := by
    exact_mod_cast cat_succ_mul n
  unfold scaledCatalan
  rw [pow_succ]
  have hn : (4 : ℝ)^n ≠ 0 := by positivity
  field_simp
  linear_combination 2*h

private theorem pda_limitMass_eq (j : ℕ) :
    (limitMass .pda (j+2) : ℝ) = scaledCatalan (j+1) := by
  rw [limitMass, scaledCatalan, show j+2-1 = j+1 by omega]
  push_cast
  rfl

private theorem pda_mass_sum (N : ℕ) :
    (∑ j ∈ range N, (limitMass .pda (j+2) : ℝ)) =
      1 - 2*((N : ℝ)+2)*scaledCatalan (N+1) := by
  induction N with
  | zero =>
    have h : cat 1 = 1 := rfl
    norm_num [scaledCatalan, h]
  | succ N ih =>
    rw [sum_range_succ, ih, pda_limitMass_eq]
    push_cast
    have h := scaledCatalan_step (N+1)
    push_cast at h
    linear_combination h

theorem limitMass_nonneg (M : Model) (k : ℕ) : 0 ≤ (limitMass M k : ℝ) := by
  cases M <;> rw [limitMass] <;> positivity

theorem limitMass_summable (M : Model) :
    Summable (fun j : ℕ => (limitMass M (j+2) : ℝ)) := by
  cases M
  · exact (yule_mass_hasSum 2 (by decide)).summable
  · refine summable_of_sum_range_le (c := 1) (fun j => limitMass_nonneg _ _) fun N => ?_
    rw [pda_mass_sum]
    have h := scaledCatalan_nonneg (N+1)
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ)+2 by positivity) h]

private theorem limitMass_sum_le (M : Model) :
    (∑' j : ℕ, (limitMass M (j+2) : ℝ)) ≤ 1 := by
  cases M
  · rw [(yule_mass_hasSum 2 (by decide)).tsum_eq]; norm_num
  · refine Real.tsum_le_of_sum_range_le (fun _ => limitMass_nonneg _ _) fun N => ?_
    rw [pda_mass_sum]
    have h := scaledCatalan_nonneg (N+1)
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ)+2 by positivity) h]

theorem tollSeries_summable (M : Model) :
    Summable (fun j : ℕ => ((limitMass M (j+2) * tau M (j+2) : ℚ) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (limitMass_summable M)
  · rw [Rat.cast_mul]
    exact mul_nonneg (limitMass_nonneg _ _) (by exact_mod_cast tau_nonneg M (j+2))
  · rw [Rat.cast_mul]
    exact mul_le_of_le_one_right (limitMass_nonneg _ _)
      (by exact_mod_cast tau_le_one M (j+2) (by omega))

theorem certified_tail (M : Model) (K : ℕ) (hK : 2 ≤ K) :
    0 ≤ slope M - (slopePartial M K : ℝ) ∧
      slope M - (slopePartial M K : ℝ) ≤ (slopeError M K : ℝ) := by
  have hrange : Icc 2 K = Ico 2 (K+1) := by ext k; simp
  have hp (f : ℕ → ℚ) : (↑(∑ k ∈ Icc 2 K, f k) : ℝ) =
      ∑ j ∈ range (K-1), (f (j+2) : ℝ) := by
    rw [hrange, sum_Ico_eq_sum_range, show K+1-2 = K-1 by omega]
    push_cast
    simp only [Nat.add_comm 2]
  have ht := tollSeries_summable M
  have hm := limitMass_summable M
  have ht' := ht.sum_add_tsum_nat_add (K-1)
  have hm' := hm.sum_add_tsum_nat_add (K-1)
  have hEt : slope M - (slopePartial M K : ℝ) =
      ∑' j : ℕ, ((limitMass M (j+(K-1)+2) * tau M (j+(K-1)+2) : ℚ) : ℝ) := by
    unfold slope slopePartial
    rw [hp]
    linarith
  rw [hEt]
  constructor
  · exact tsum_nonneg fun j => by
      rw [Rat.cast_mul]
      exact mul_nonneg (limitMass_nonneg _ _) (by exact_mod_cast tau_nonneg M (j+(K-1)+2))
  · have hmTail := (summable_nat_add_iff (K-1)).2 hm
    have htTail := (summable_nat_add_iff (K-1)).2 ht
    let c : ℝ := (Nat.clog 2 (K+1) : ℝ)⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hb : ∀ j : ℕ, (tau M (j+(K-1)+2) : ℝ) ≤ c := by
      intro j
      have hq := tau_le_inv_clog M (j+(K-1)+2) (by omega)
      have hcast := (Rat.cast_le (K := ℝ)).mpr hq
      rw [Rat.cast_inv, Rat.cast_natCast] at hcast
      exact hcast.trans (inv_anti₀ (by exact_mod_cast Nat.clog_pos (by decide) (show 1<K+1 by omega))
        (by exact_mod_cast Nat.clog_mono_right 2 (show K+1 ≤ j+(K-1)+2 by omega)))
    have hcmp := htTail.tsum_le_tsum
      (g := fun j : ℕ => (limitMass M (j+(K-1)+2) : ℝ) * c)
      (fun j => by rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left (hb j) (limitMass_nonneg _ _))
      (hmTail.mul_right c)
    rw [hmTail.tsum_mul_right] at hcmp
    apply hcmp.trans
    rw [slopeError, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, hp, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hc
    have hs := limitMass_sum_le M
    linarith

end BOne
