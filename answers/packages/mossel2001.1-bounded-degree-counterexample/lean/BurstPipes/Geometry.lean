import BurstPipes.Defs

namespace BurstPipes

open scoped BigOperators
open Filter

theorem burst_pos (j : ℕ) : 0 < burst j := by
  exact pow_pos (by norm_num) _

theorem burst_succ (j : ℕ) : burst (j + 1) = 16 * burst j := by
  simp [burst, pow_succ, Nat.mul_comm]

theorem totalBurst_succ (j : ℕ) : totalBurst (j + 1) = totalBurst j + burst (j + 1) := by
  simp only [totalBurst, Finset.sum_range_succ]

/-- Lemma 3.1(a): at every position in a burst--pipe stage, the level has
at least `2^depth` vertices. -/
theorem phase_level_bound (s h t : ℕ) (ht : t ≤ 4 * h) :
    2 ^ phaseDepth s t ≤ 16 ^ phaseExponent s h t := by
  have he : phaseDepth s t ≤ 4 * phaseExponent s h t := by
    unfold phaseDepth phaseExponent
    by_cases hh : t ≤ h
    · rw [min_eq_left hh]
      omega
    · rw [min_eq_right (le_of_not_ge hh)]
      omega
  calc
    2 ^ phaseDepth s t ≤ 2 ^ (4 * phaseExponent s h t) :=
      Nat.pow_le_pow_right (by norm_num) he
    _ = (2 ^ 4) ^ phaseExponent s h t := pow_mul _ _ _
    _ = _ := by norm_num

/-- Lemma 3.1(b): equality at the end of each complete stage. -/
theorem endpoint_level_identity (j : ℕ) : pipeCount j = 2 ^ endDepth j := by
  unfold pipeCount endDepth
  calc
    16 ^ totalBurst j = (2 ^ 4) ^ totalBurst j := by norm_num
    _ = 2 ^ (4 * totalBurst j) := (pow_mul _ _ _).symm

theorem endDepth_unbounded (j : ℕ) : j + 1 ≤ endDepth j := by
  have hsum : j + 1 ≤ totalBurst j := by
    calc
      j + 1 = ∑ _i ∈ Finset.range (j + 1), (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.range (j + 1), burst i :=
        Finset.sum_le_sum fun i _ => burst_pos i
      _ = totalBurst j := rfl
  unfold endDepth
  omega

theorem theta_nonneg : 0 ≤ theta := by norm_num [theta]
theorem theta_le_one : theta ≤ 1 := by norm_num [theta]
theorem ratio_nonneg : 0 ≤ ratio := by norm_num [ratio, theta]
theorem ratio_lt_one : ratio < 1 := by norm_num [ratio, theta]

theorem budget_nonneg (j : ℕ) : 0 ≤ budget j := by
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg theta_nonneg _)

/-- Lemma 3.2(a): exact multiplicative decay of the pipe budget. -/
theorem budget_step (j : ℕ) : budget (j + 1) = budget j * ratio ^ burst j := by
  have he : 6 * (16 * burst j) = 6 * burst j + 90 * burst j := by omega
  simp only [budget, totalBurst_succ, burst_succ, he, pow_add, pow_mul, ratio, mul_pow]
  ring

theorem ratio_pow_le (j : ℕ) : ratio ^ burst j ≤ ratio := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (burst_pos j))
  rw [hk, pow_succ]
  have hb : ratio ^ k ≤ 1 := pow_le_one₀ ratio_nonneg ratio_lt_one.le
  calc
    ratio ^ k * ratio ≤ 1 * ratio := mul_le_mul_of_nonneg_right hb ratio_nonneg
    _ = ratio := one_mul _

/-- Lemma 3.2(b): an ordinary geometric bound is already enough. -/
theorem budget_geometric (j : ℕ) : budget j ≤ budget 0 * ratio ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [budget_step]
    calc
      budget j * ratio ^ burst j ≤ budget j * ratio :=
        mul_le_mul_of_nonneg_left (ratio_pow_le j) (budget_nonneg j)
      _ ≤ (budget 0 * ratio ^ j) * ratio :=
        mul_le_mul_of_nonneg_right ih ratio_nonneg
      _ = budget 0 * ratio ^ (j + 1) := by rw [pow_succ]; ring

set_option maxRecDepth 2048 in
theorem budget_tendsto_zero : Tendsto budget atTop (nhds 0) := by
  have hpow : Tendsto (fun j : ℕ => ratio ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ) ratio_nonneg ratio_lt_one
  have hupper : Tendsto (fun j : ℕ => budget 0 * ratio ^ j) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hpow
  exact squeeze_zero budget_nonneg budget_geometric hupper

end BurstPipes
