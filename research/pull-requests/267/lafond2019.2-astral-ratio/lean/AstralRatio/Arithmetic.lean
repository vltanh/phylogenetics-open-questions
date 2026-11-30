module

public import Mathlib

@[expose] public section

namespace AstralRatio

def instanceOpt (k H M : ℕ) : ℚ :=
  (k : ℚ) * ((k : ℚ) + H - 1) * M^2 +
    2 * M * H * (k.choose 2 : ℚ) + 4 * M * (k.choose 3 : ℚ) +
    H * (k.choose 3 : ℚ) + 2 * (k.choose 4 : ℚ)

def instanceGap (k H M : ℕ) : ℚ :=
  ((H : ℚ) * ((k : ℚ) - 2) + ((k : ℚ) - 1) * ((k : ℚ) - 3)) * M^2

theorem choose_two_cast (k : ℕ) :
    (k.choose 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 = 1 + 1 by rfl, Nat.choose_succ_succ]
    push_cast
    rw [Nat.choose_one_right, ih]
    push_cast
    ring

theorem choose_three_cast (k : ℕ) :
    (k.choose 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 3 = 2 + 1 by rfl, Nat.choose_succ_succ]
    push_cast
    rw [choose_two_cast, ih]
    push_cast
    ring

theorem choose_four_cast (k : ℕ) :
    (k.choose 4 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) *
      ((k : ℚ) - 2) * ((k : ℚ) - 3) / 24 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 = 3 + 1 by rfl, Nat.choose_succ_succ]
    push_cast
    rw [choose_three_cast, ih]
    push_cast
    ring

theorem baseline_cubic (k t : ℕ) :
    instanceOpt k t t = (k : ℚ) * t^3 + 2 * k * ((k : ℚ) - 1) * t^2 +
      5 * (k.choose 3 : ℚ) * t + 2 * (k.choose 4 : ℚ) := by
  rw [instanceOpt, choose_two_cast]
  ring

theorem gap_cubic (k t : ℕ) :
    instanceGap k t t = ((k : ℚ) - 2) * t^3 +
      ((k : ℚ) - 1) * ((k : ℚ) - 3) * t^2 := by
  unfold instanceGap
  ring

def ratio (k t : ℕ) : ℚ :=
  (instanceOpt k t t + instanceGap k t t) / instanceOpt k t t

def sharpFactor (k : ℕ) : ℚ := 2 - 2 / (k : ℚ)

def gapNumerator (k t : ℕ) : ℚ :=
  (k : ℚ) * ((k : ℚ) - 1)^2 * t^2 +
    ((k : ℚ) - 2) * (5 * (k.choose 3 : ℚ) * t + 2 * (k.choose 4 : ℚ))

theorem exact_gap_numerator (k t : ℕ) :
    ((k : ℚ) - 2) * instanceOpt k t t - (k : ℚ) * instanceGap k t t =
      gapNumerator k t := by
  rw [baseline_cubic, gap_cubic]
  unfold gapNumerator
  ring

theorem baseline_positive (k t : ℕ) (hk : 3 ≤ k) (ht : 1 ≤ t) :
    0 < instanceOpt k t t := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hk1 : (1 : ℚ) < k := by linarith
  have hk2 : (2 : ℚ) < k := by linarith
  have hkSub1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hkSub2 : (0 : ℚ) < (k : ℚ) - 2 := by linarith
  have hc3 : (0 : ℚ) ≤ k.choose 3 := by positivity
  have hc4 : (0 : ℚ) ≤ k.choose 4 := by positivity
  rw [baseline_cubic]
  have hmain : (0 : ℚ) < k * (t : ℚ)^3 := by positivity
  have hrest : (0 : ℚ) ≤ 2 * k * ((k : ℚ) - 1) * t^2 +
      5 * (k.choose 3 : ℚ) * t + 2 * (k.choose 4 : ℚ) := by positivity
  linarith

theorem exact_ratio_gap (k t : ℕ) (hk : 3 ≤ k) (ht : 1 ≤ t) :
    sharpFactor k - ratio k t =
      gapNumerator k t / ((k : ℚ) * instanceOpt k t t) := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hI := baseline_positive k t hk ht
  unfold sharpFactor ratio
  field_simp [ne_of_gt hkq, ne_of_gt hI]
  nlinarith [exact_gap_numerator k t]

def gapCoefficient (k : ℕ) : ℚ :=
  (k : ℚ) * ((k : ℚ) - 1)^2 +
    ((k : ℚ) - 2) * (5 * (k.choose 3 : ℚ) + 2 * (k.choose 4 : ℚ))

theorem finite_gap_bound (k t : ℕ) (hk : 3 ≤ k) (ht : 1 ≤ t) :
    0 < sharpFactor k - ratio k t ∧
      sharpFactor k - ratio k t ≤ gapCoefficient k / ((k : ℚ)^2 * t) := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hk1 : (1 : ℚ) < k := by linarith
  have hk2 : (2 : ℚ) < k := by linarith
  have hkSub1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hkSub2 : (0 : ℚ) < (k : ℚ) - 2 := by linarith
  have hkpos : (0 : ℚ) < k := by linarith
  have htpos : (0 : ℚ) < t := by linarith
  have hI := baseline_positive k t hk ht
  have h3 : (0 : ℚ) ≤ k.choose 3 := by positivity
  have h4 : (0 : ℚ) ≤ k.choose 4 := by positivity
  have ht2 : (t : ℚ) ≤ (t : ℚ)^2 := by nlinarith
  have h12 : (1 : ℚ) ≤ (t : ℚ)^2 := by nlinarith
  have hNpos : 0 < gapNumerator k t := by
    unfold gapNumerator
    have hmain : (0 : ℚ) < k * ((k : ℚ) - 1)^2 * t^2 := by positivity
    have hrest : (0 : ℚ) ≤ ((k : ℚ) - 2) *
        (5 * (k.choose 3 : ℚ) * t + 2 * (k.choose 4 : ℚ)) := by positivity
    linarith
  have hN : gapNumerator k t ≤ gapCoefficient k * (t : ℚ)^2 := by
    unfold gapNumerator gapCoefficient
    have h31 := mul_le_mul_of_nonneg_left ht2 (show (0 : ℚ) ≤ 5 * k.choose 3 by positivity)
    have h41 := mul_le_mul_of_nonneg_left h12 (show (0 : ℚ) ≤ 2 * k.choose 4 by positivity)
    have hrest := mul_le_mul_of_nonneg_left (add_le_add h31 h41)
      (show (0 : ℚ) ≤ (k : ℚ) - 2 by linarith)
    nlinarith
  have hbase : (k : ℚ) * (t : ℚ)^3 ≤ instanceOpt k t t := by
    rw [baseline_cubic]
    have hr : (0 : ℚ) ≤ 2 * k * ((k : ℚ) - 1) * t^2 +
        5 * (k.choose 3 : ℚ) * t + 2 * (k.choose 4 : ℚ) := by positivity
    linarith
  have hC : 0 ≤ gapCoefficient k := by unfold gapCoefficient; positivity
  rw [exact_ratio_gap k t hk ht]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < k * instanceOpt k t t)
      (by positivity : (0 : ℚ) < (k : ℚ)^2 * t)).mpr
    have hNscaled := mul_le_mul_of_nonneg_right hN
      (show (0 : ℚ) ≤ (k : ℚ)^2 * t by positivity)
    have hIscaled := mul_le_mul_of_nonneg_left hbase
      (show (0 : ℚ) ≤ gapCoefficient k * k by positivity)
    nlinarith

/-- For every fixed number k≥3 of inputs, actual family ratios approach
    2−2/k. This is a finite ε statement, not a floating-point limit check. -/
theorem sharp_family (k : ℕ) (hk : 3 ≤ k) (ε : ℚ) (hε : 0 < ε) :
    ∃ t : ℕ, 1 ≤ t ∧ sharpFactor k - ε < ratio k t := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨t, ht⟩ := exists_nat_gt (max (1 : ℚ)
    (gapCoefficient k / ((k : ℚ)^2 * ε)))
  have ht1q : (1 : ℚ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by exact_mod_cast (le_of_lt ht1q)
  have htpos : (0 : ℚ) < t := by linarith
  have hratio := (finite_gap_bound k t hk ht1).2
  have htbound : gapCoefficient k / ((k : ℚ)^2 * ε) < t :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have hdiv : gapCoefficient k / ((k : ℚ)^2 * t) < ε := by
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < (k : ℚ)^2 * t)).mpr
    have hh := (div_lt_iff₀ (by positivity : (0 : ℚ) < (k : ℚ)^2 * ε)).mp htbound
    nlinarith
  exact ⟨t, ht1, by linarith⟩

end AstralRatio
