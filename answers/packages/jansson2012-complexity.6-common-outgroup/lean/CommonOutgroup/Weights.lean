module

public import CommonOutgroup.Instances

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {m t p k s n : ℕ}

theorem push_weight (hp : 1 ≤ p) (ht : p ≤ t) (hs : t + p ≤ s) :
    localWeight s p ≤ localWeight s t := by
  unfold localWeight
  zify [hp, hp.trans ht, show p ≤ s by omega, show t ≤ s by omega] at *
  nlinarith

theorem split_identity (hk : m + t = k) (hs : k < s) :
    m * localWeight s m + t * localWeight s t + m * t * (4 + 2 * (s - k - 1)) =
      k * localWeight s k + m * t * k := by
  by_cases hm : m = 0
  · subst m
    simp only [zero_add] at hk
    subst t
    simp
  by_cases ht : t = 0
  · subst t
    simp only [add_zero] at hk
    subst m
    simp
  unfold localWeight
  zify [show 1 ≤ m by omega, show 1 ≤ t by omega, show 1 ≤ k by omega,
    show m ≤ s by omega, show t ≤ s by omega, show k ≤ s by omega,
    show 1 ≤ s - k by omega] at *
  rw [← hk]
  ring

theorem balanced_product (hk : m + t = n - 1) :
    m * t ≤ (n / 2) * ((n - 1) / 2) := by
  rcases le_total m t with h | h
  · have hm : m ≤ (n - 1) / 2 := by omega
    have ht : n / 2 ≤ t := by omega
    have hn : n / 2 + (n - 1) / 2 = m + t := by omega
    nlinarith [congrArg (fun x => x * m) hn, Nat.mul_le_mul_left 1 (show m ≤ n / 2 by omega)]
  · have ht : t ≤ (n - 1) / 2 := by omega
    have hm : n / 2 ≤ m := by omega
    have hn : n / 2 + (n - 1) / 2 = m + t := by omega
    nlinarith [congrArg (fun x => x * t) hn, Nat.mul_le_mul_left 1 (show t ≤ n / 2 by omega)]

theorem half_product_bound (n : ℕ) :
    baseWeight n ≤ 4 * (n / 2 * ((n - 1) / 2)) := by
  have h₁ : n - 1 ≤ 2 * (n / 2) := by omega
  have h₂ : n - 2 ≤ 2 * ((n - 1) / 2) := by omega
  exact (Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by ring))

theorem product_gain (hk : m + t = k) (hn : k < n) :
    baseWeight n * (m * t * (k - 4)) ≤ surplus n * (k * (k - 1)) := by
  by_cases hl : k ≤ 4
  · rw [Nat.sub_eq_zero_of_le hl]
    simp
  by_cases he : k = n - 1
  · have hd : baseWeight n = k * (k - 1) := by rw [he]; rfl
    rw [hd,show k - 4 = n - 5 by omega,mul_comm (k * (k - 1))]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (balanced_product (hk.trans he)))
  have hmt : 4 * (m * t) ≤ k * k := by
    rw [← hk]
    nlinarith [sq_nonneg ((m : ℤ) - (t : ℤ))]
  have hsmall : (k - 4) * k ≤ (k - 3) * (k - 1) := by
    zify [show 4 ≤ k by omega,show 3 ≤ k by omega,show 1 ≤ k by omega]
    nlinarith
  have hu : baseWeight n * (k - 3) ≤ 4 * surplus n := by
    refine (Nat.mul_le_mul (half_product_bound n) (show k - 3 ≤ n - 5 by omega)).trans ?_
    unfold surplus
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = baseWeight n * (4 * (m * t) * (k - 4)) := by ring
    _ ≤ baseWeight n * (k * k * (k - 4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmt)
    _ = baseWeight n * k * ((k - 4) * k) := by ring
    _ ≤ baseWeight n * k * ((k - 3) * (k - 1)) := Nat.mul_le_mul_left _ hsmall
    _ = baseWeight n * (k - 3) * (k * (k - 1)) := by ring
    _ ≤ 4 * surplus n * (k * (k - 1)) := Nat.mul_le_mul_right _ hu
    _ = _ := by ring

theorem split_bound (hk : m + t = k) (hs : k < s) (hn : s ≤ n) :
    baseWeight n * (m * localWeight s m + t * localWeight s t) ≤
      (baseWeight n + surplus n) * (k * localWeight s k) := by
  have hid := split_identity hk hs
  have hx : m * localWeight s m + t * localWeight s t ≤
      k * localWeight s k + m * t * (k - 4) := by
    have ha := Nat.mul_le_mul_left (m*t)
      (show k ≤ 4 + 2 * (s - k - 1) + (k - 4) by omega)
    rw [Nat.mul_add] at ha
    omega
  refine (Nat.mul_le_mul_left _ hx).trans ?_
  rw [Nat.mul_add, Nat.add_mul]
  refine Nat.add_le_add_left ((product_gain hk (hs.trans_le hn)).trans ?_) _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.le_mul_of_pos_right _ (by omega)

end

end CommonOutgroup
