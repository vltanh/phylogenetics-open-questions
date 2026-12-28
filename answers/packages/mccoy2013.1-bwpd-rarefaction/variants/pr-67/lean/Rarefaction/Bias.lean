import Rarefaction.Mean
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Rarefaction
open Finset

/-- Double counting: each individual occurs in the same number of size-m samples. -/
theorem sum_sample_totals {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (v : α → ℝ) :
    (∑ S ∈ U.powersetCard m, ∑ i ∈ S, v i) =
      ((U.card-1).choose (m-1) : ℝ) * ∑ i ∈ U, v i := by
  have hs (S : Finset α) (hS : S ∈ U.powersetCard m) :
      (∑ i ∈ S, v i) = ∑ i ∈ U, if i ∈ S then v i else 0 := by
    rw [← sum_filter]
    have hfilter : U.filter (fun i => i ∈ S) = S := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_powersetCard.mp hS).1 h, h⟩⟩
    rw [hfilter]
  calc
    _ = ∑ S ∈ U.powersetCard m, ∑ i ∈ U, if i ∈ S then v i else 0 :=
      sum_congr rfl hs
    _ = ∑ i ∈ U, ∑ S ∈ U.powersetCard m, if i ∈ S then v i else 0 := sum_comm
    _ = ∑ i ∈ U, ((U.card-1).choose (m-1) : ℝ) * v i := by
      apply sum_congr rfl
      intro i hi
      have hc := card_filter_powersetCard_subset ({i} : Finset α) U m
        (by simpa using hi) (by simpa using (Nat.succ_le_of_lt hm))
      simp only [card_singleton, singleton_subset_iff] at hc
      rw [← sum_filter]
      simp [hc, nsmul_eq_mul]
    _ = _ := (mul_sum _ _ _).symm

/-- Uniform subsampling preserves the expected average of arbitrary read values. -/
theorem sampleMean_average {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ) :
    sampleMean U m (fun S => (∑ i ∈ S, v i) / m) = (∑ i ∈ U, v i) / U.card := by
  have hN : 0 < U.card := lt_of_lt_of_le hm hmN
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN0 : (U.card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hC0 : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hmN).ne'
  have hchoose : (U.card : ℝ) * ((U.card-1).choose (m-1) : ℝ) =
      (U.card.choose m : ℝ) * m := by
    have h := Nat.add_one_mul_choose_eq (U.card-1) (m-1)
    have hn' : U.card-1+1 = U.card := by omega
    have hm' : m-1+1 = m := by omega
    rw [hn', hm'] at h
    exact_mod_cast h
  unfold sampleMean
  rw [← sum_div, sum_sample_totals U m hm v]
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * (∑ i ∈ U, v i)) hchoose]

/-- Jensen bound for finite-population rarefaction, including fractional read placements. -/
theorem sampleMean_concave_le {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      g ((∑ i ∈ U, v i) / U.card) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : (0 : ℝ) < U.card.choose m := by exact_mod_cast Nat.choose_pos hmN
  have hw : ∑ S ∈ U.powersetCard m, (1 / (U.card.choose m : ℝ)) = 1 := by
    simp [nsmul_eq_mul, hC.ne']
  have hmem (S : Finset α) (hS : S ∈ U.powersetCard m) :
      (∑ i ∈ S, v i) / m ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hSU, hSm⟩ := mem_powersetCard.mp hS
    constructor
    · exact div_nonneg (sum_nonneg (fun i hi => (hv i (hSU hi)).1)) hmR.le
    · apply (div_le_one hmR).mpr
      calc
        (∑ i ∈ S, v i) ≤ ∑ _i ∈ S, (1 : ℝ) :=
          sum_le_sum (fun i hi => (hv i (hSU hi)).2)
        _ = m := by simp [hSm]
  have hj := hg.le_map_sum (t := U.powersetCard m)
    (w := fun _ => 1 / (U.card.choose m : ℝ))
    (p := fun S => (∑ i ∈ S, v i) / m)
    (fun _ _ => (one_div_pos.mpr hC).le) hw hmem
  have heq (F : Finset α → ℝ) :
      (∑ S ∈ U.powersetCard m, (1 / (U.card.choose m : ℝ)) • F S) =
        sampleMean U m F := by
    simp [sampleMean, smul_eq_mul, div_eq_mul_inv, mul_comm, sum_mul]
  rw [heq, heq, sampleMean_average U m hm hmN v] at hj
  exact hj

/-- The continuous balance profile is concave throughout the biologically used exponent range. -/
theorem concave_balance_profile (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => (2 * min x (1-x)) ^ θ) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hbase (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ 2 * min z (1-z) := by
    exact mul_nonneg (by norm_num) (le_min hz.1 (sub_nonneg.mpr hz.2))
  have hleft := mul_le_mul_of_nonneg_left (min_le_left x (1-x)) ha
  have hright := mul_le_mul_of_nonneg_left (min_le_left y (1-y)) hb
  have hleft' := mul_le_mul_of_nonneg_left (min_le_right x (1-x)) ha
  have hright' := mul_le_mul_of_nonneg_left (min_le_right y (1-y)) hb
  have hmix : a * (2 * min x (1-x)) + b * (2 * min y (1-y)) ≤
      2 * min (a*x+b*y) (1-(a*x+b*y)) := by
    calc
      _ = 2 * (a * min x (1-x) + b * min y (1-y)) := by ring
      _ ≤ 2 * min (a*x+b*y) (1-(a*x+b*y)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply le_min
        · exact add_le_add hleft hright
        · nlinarith
  have hp := (Real.concaveOn_rpow hθ0 hθ1).2 (hbase x hx) (hbase y hy) ha hb hab
  have hnon := add_nonneg (mul_nonneg ha (hbase x hx)) (mul_nonneg hb (hbase y hy))
  exact hp.trans (Real.rpow_le_rpow hnon hmix hθ0)

/-- Rarefaction has downward bias for balance powers, even with fractional per-read placements. -/
theorem expected_balance_profile_le {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sampleMean U m (fun S => (2 * min ((∑ i ∈ S, v i) / m)
      (1-(∑ i ∈ S, v i) / m)) ^ θ) ≤
    (2 * min ((∑ i ∈ U, v i) / U.card) (1-(∑ i ∈ U, v i) / U.card)) ^ θ := by
  exact sampleMean_concave_le U m hm hmN v hv _ (concave_balance_profile θ hθ0 hθ1)

end Rarefaction
