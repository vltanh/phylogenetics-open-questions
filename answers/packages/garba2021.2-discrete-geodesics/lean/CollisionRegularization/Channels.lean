import CollisionRegularization.Defs

namespace CollisionRegularization
open scoped BigOperators
open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

theorem push_isLaw (p : A → ℝ) (K : A → B → ℝ)
    (hp : IsLaw p) (hK : IsKernel K) : IsLaw (push K p) := by
  constructor
  · intro b
    exact sum_nonneg (fun a _ => mul_nonneg (hp.1 a) (hK.1 a b))
  · calc
      ∑ b, push K p b = ∑ a, p a * ∑ b, K a b := by
        simp only [push, mul_sum]
        exact sum_comm
      _ = 1 := by simp_rw [hK.2, mul_one]; exact hp.2

theorem h2_nonneg (p q : A → ℝ) : 0 ≤ h2 p q :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem h2_expand (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    h2 p q = (∑ a, p a) + (∑ a, q a) -
      2 * ∑ a, Real.sqrt (p a) * Real.sqrt (q a) := by
  calc
    h2 p q = ∑ a, (p a + q a - 2 * (Real.sqrt (p a) * Real.sqrt (q a))) := by
      apply sum_congr rfl
      intro a _
      nlinarith [Real.sq_sqrt (hp a), Real.sq_sqrt (hq a)]
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, mul_sum]

theorem affinity_le (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    (∑ a, Real.sqrt (p a) * Real.sqrt (q a)) ≤
      Real.sqrt (∑ a, p a) * Real.sqrt (∑ a, q a) := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset A)
    (fun a => Real.sqrt (p a)) (fun a => Real.sqrt (q a))
  have ep : (∑ a, Real.sqrt (p a) ^ 2) = ∑ a, p a :=
    sum_congr rfl (fun a _ => Real.sq_sqrt (hp a))
  have eq : (∑ a, Real.sqrt (q a) ^ 2) = ∑ a, q a :=
    sum_congr rfl (fun a _ => Real.sq_sqrt (hq a))
  rw [ep, eq] at cs
  have sp := Real.sq_sqrt (sum_nonneg (s := univ) (fun a _ => hp a))
  have sq := Real.sq_sqrt (sum_nonneg (s := univ) (fun a _ => hq a))
  apply (sq_le_sq₀ (sum_nonneg (fun a _ => mul_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  calc
    _ ≤ (∑ a, p a) * ∑ a, q a := cs
    _ = _ := by rw [mul_pow, sp, sq]

theorem merge_contraction (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    (Real.sqrt (∑ a, p a) - Real.sqrt (∑ a, q a)) ^ 2 ≤ h2 p q := by
  rw [h2_expand p q hp hq]
  have ha := affinity_le p q hp hq
  have hp' := Real.sq_sqrt (sum_nonneg (s := univ) (fun a _ => hp a))
  have hq' := Real.sq_sqrt (sum_nonneg (s := univ) (fun a _ => hq a))
  nlinarith

theorem weighted_sqrt_difference (p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 ≤ c) :
    (Real.sqrt (p * c) - Real.sqrt (q * c)) ^ 2 =
      c * (Real.sqrt p - Real.sqrt q) ^ 2 := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq]
  calc
    _ = (Real.sqrt c) ^ 2 * (Real.sqrt p - Real.sqrt q) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hc]

/-- Data processing for squared Hellinger distance; no strict positivity is required. -/
theorem channel_contraction (p q : A → ℝ) (K : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hK : IsKernel K) :
    h2 (push K p) (push K q) ≤ h2 p q := by
  calc
    h2 (push K p) (push K q) ≤
        ∑ b, h2 (fun a => p a * K a b) (fun a => q a * K a b) := by
      apply sum_le_sum
      intro b _
      exact merge_contraction _ _ (fun a => mul_nonneg (hp a) (hK.1 a b))
        (fun a => mul_nonneg (hq a) (hK.1 a b))
    _ = ∑ a, (∑ b, K a b) * (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 := by
      simp only [h2]
      simp_rw [weighted_sqrt_difference _ _ _ (hp _) (hq _) (hK.1 _ _)]
      rw [sum_comm]
      simp only [sum_mul]
    _ = h2 p q := by simp only [hK.2, one_mul, h2]

/-- Convexity with a shared mixing distribution, also valid at zero cells. -/
theorem mixture_contraction (p : A → ℝ) (K J : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hK : ∀ a b, 0 ≤ K a b) (hJ : ∀ a b, 0 ≤ J a b) :
    h2 (push K p) (push J p) ≤ ∑ a, p a * h2 (K a) (J a) := by
  calc
    h2 (push K p) (push J p) ≤
        ∑ b, h2 (fun a => p a * K a b) (fun a => p a * J a b) := by
      apply sum_le_sum
      intro b _
      exact merge_contraction _ _ (fun a => mul_nonneg (hp a) (hK a b))
        (fun a => mul_nonneg (hp a) (hJ a b))
    _ = ∑ a, p a * h2 (K a) (J a) := by
      simp only [h2, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [mul_comm (p a) (K a b), mul_comm (p a) (J a b)]
      exact weighted_sqrt_difference _ _ _ (hK a b) (hJ a b) (hp a)

theorem channel_hellinger_contraction (p q : A → ℝ) (K : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hK : IsKernel K) :
    hellinger (push K p) (push K q) ≤ hellinger p q :=
  Real.sqrt_le_sqrt (channel_contraction p q K hp hq hK)

end CollisionRegularization
