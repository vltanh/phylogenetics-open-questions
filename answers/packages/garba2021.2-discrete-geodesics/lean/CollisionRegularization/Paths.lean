import CollisionRegularization.Noise

namespace CollisionRegularization
open scoped BigOperators
open Finset

variable {A : Type*} [Fintype A]

theorem budget_of_lipschitz (γ : ℝ → A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hγ : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      hellinger (γ u) (γ v) ≤ C * |u - v|) : Budget γ C := by
  intro m t ht htI
  calc
    ∑ i ∈ range m, hellinger (γ (t i)) (γ (t (i + 1))) ≤
        ∑ i ∈ range m, C * (t (i + 1) - t i) := by
      apply sum_le_sum
      intro i _
      have hh := hγ (t i) (t (i + 1)) (htI i).1 (htI i).2
        (htI (i + 1)).1 (htI (i + 1)).2
      simpa only [abs_of_nonpos (sub_nonpos.mpr (ht (Nat.le_succ i))), neg_sub] using hh
    _ = C * (t m - t 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ C := by
      calc
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith [(htI m).2, (htI 0).1]) hC
        _ = C := mul_one C

theorem middle_budget (n : ℕ) (s L : ℝ) (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsLaw (γ t))
    (hL : Budget γ L) : Budget (middlePath n s γ) L := by
  intro m t ht htI
  refine le_trans ?_ (hL m t ht htI)
  apply sum_le_sum
  intro i _
  exact regularize_contraction n s (γ (t i)) (γ (t (i + 1)))
    (hγ _ (htI i).1 (htI i).2) (hγ _ (htI (i + 1)).1 (htI (i + 1)).2)

theorem angle_mul_unit (s t : ℝ) (hs : Angle s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Angle (s * t) := by
  constructor
  · exact mul_nonneg hs.1 ht0
  · have hh := mul_le_mul_of_nonneg_left ht1 hs.1
    nlinarith [hs.2]

theorem left_budget (n : ℕ) (s : ℝ) (hs : Angle s)
    (p : Character n → ℝ) (hp : IsLaw p) :
    Budget (leftBridge n s p) (Real.sqrt n * s) := by
  apply budget_of_lipschitz _ _ (mul_nonneg (Real.sqrt_nonneg _) hs.1)
  intro u v hu0 hu1 hv0 hv1
  have hh := regularize_angle_bound n (s * u) (s * v)
    (angle_mul_unit s u hs hu0 hu1) (angle_mul_unit s v hs hv0 hv1) p hp
  calc
    _ ≤ Real.sqrt n * |s * u - s * v| := hh
    _ = (Real.sqrt n * s) * |u - v| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hs.1]
      ring

theorem right_budget (n : ℕ) (s : ℝ) (hs : Angle s)
    (p : Character n → ℝ) (hp : IsLaw p) :
    Budget (rightBridge n s p) (Real.sqrt n * s) := by
  apply budget_of_lipschitz _ _ (mul_nonneg (Real.sqrt_nonneg _) hs.1)
  intro u v hu0 hu1 hv0 hv1
  have hh := regularize_angle_bound n (s * (1 - u)) (s * (1 - v))
    (angle_mul_unit s (1 - u) hs (by linarith) (by linarith))
    (angle_mul_unit s (1 - v) hs (by linarith) (by linarith)) p hp
  calc
    _ ≤ Real.sqrt n * |s * (1 - u) - s * (1 - v)| := hh
    _ = (Real.sqrt n * s) * |u - v| := by
      have he : s * (1 - u) - s * (1 - v) = -(s * (u - v)) := by ring
      rw [he, abs_neg, abs_mul, abs_of_nonneg hs.1]
      ring

theorem regularize_path_certificate (n : ℕ) (s L : ℝ) (hs : Angle s)
    (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsLaw (γ t))
    (hL : Budget γ L) :
    ThreePieceCertificate n (γ 0) (γ 1)
      (leftBridge n s (γ 0)) (middlePath n s γ) (rightBridge n s (γ 1))
      (Real.sqrt n * s) L (Real.sqrt n * s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftBridge, regularize_zero]
  · simp [leftBridge, middlePath]
  · simp [rightBridge, middlePath]
  · simp [rightBridge, regularize_zero]
  · exact left_budget n s hs (γ 0) (hγ 0 le_rfl zero_le_one)
  · exact middle_budget n s L γ hγ hL
  · exact right_budget n s hs (γ 1) (hγ 1 zero_le_one le_rfl)

theorem certificate_total (n : ℕ) (s L : ℝ) :
    (Real.sqrt n * s) + L + (Real.sqrt n * s) = L + 2 * Real.sqrt n * s := by
  ring

theorem middle_probability_floor (n : ℕ) (s : ℝ) (hs : Angle s)
    (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsLaw (γ t))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    (Real.sin s ^ 2) ^ n ≤ middlePath n s γ t y :=
  regularize_floor n s hs (γ t) (hγ t ht0 ht1) y

theorem bridge_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (hp0 : ∀ y, 0 < p y)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    0 < leftBridge n s p t y := by
  rcases ht0.eq_or_lt with hzero | htpos
  · have ht : t = 0 := hzero.symm
    simpa [leftBridge, ht, regularize_zero] using hp0 y
  · exact regularize_positive n (s * t) (angle_mul_unit s t hs ht0 ht1)
      (mul_pos hs0 htpos) p hp y

theorem reverse_bridge_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (hp0 : ∀ y, 0 < p y)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    0 < rightBridge n s p t y :=
  bridge_positive n s hs hs0 p hp hp0 (1 - t) (by linarith) (by linarith) y

theorem middle_continuous (n : ℕ) (s : ℝ) (γ : ℝ → Character n → ℝ)
    (hγ : ∀ y, Continuous (fun t => γ t y)) (y : Character n) :
    Continuous (fun t => middlePath n s γ t y) := by
  unfold middlePath regularize push
  exact continuous_finsetSum _ (fun x _ => (hγ x).mul continuous_const)

theorem left_continuous (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (y : Character n) : Continuous (fun t => leftBridge n s p t y) := by
  unfold leftBridge regularize push noiseKernel noiseAmplitude
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul continuous_const
  apply Continuous.pow (f := fun t : ℝ => ∏ i, bitAmplitude (s*t) (x i) (y i)) _ 2
  apply continuous_finsetProd
  intro i _
  unfold bitAmplitude
  split_ifs <;> fun_prop

theorem right_continuous (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (y : Character n) : Continuous (fun t => rightBridge n s p t y) := by
  have hh := (left_continuous n s p y).comp (show Continuous (fun t : ℝ => 1 - t) by fun_prop)
  exact hh

/-- The certificate can meet any chosen additive error budget. -/
theorem certificate_error (n : ℕ) (s ε : ℝ) (hs : Angle s)
    (hε : 2 * Real.sqrt n * s ≤ ε) (L : ℝ) :
    (Real.sqrt n * s) + L + (Real.sqrt n * s) ≤ L + ε := by
  rw [certificate_total]
  linarith

end CollisionRegularization
