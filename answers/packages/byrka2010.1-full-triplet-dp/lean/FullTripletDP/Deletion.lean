module

public import FullTripletDP.Chain
public import FullTripletDP.LimitDefs

@[expose] public section

namespace FullTripletDP

private theorem extended_step (a b c d : ℕ) :
    link a b c d + best d ≤ best (a + b + c + d) := by
  by_cases he : a + b + c = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    simp [ha, hb, hc, link, choose2]
  by_cases hd : d = 0
  · have h₀ : best 0 = 0 := by simpa [choose3] using best_bound 0
    simp [hd, h₀, link]
    by_cases ha : a = 0
    · simp [ha, choose2]
    by_cases hc : c = 0
    · simp [hc]
    have h := best_upper a b 0 c (by omega) (by omega)
    simp [link, choose2_add] at h
    nlinarith only [h, Nat.zero_le (c * choose2 b), Nat.zero_le (c * a * b),
      Nat.zero_le (best c)]
  exact best_upper _ _ _ _ (by omega) (by omega)

private theorem drop_a (a b c d : ℕ) :
    a * link (a - 1) b c d + 2 * choose2 a * (c + d) + 2 * a * d * (b + c) +
      a * b * c = a * link a b c d := by
  cases a with
  | zero => simp [choose2]
  | succ a =>
      simp only [Nat.succ_sub_one, link, choose2_add]
      simp only [choose2]
      nlinarith only [congrArg (fun x => x * (c + d)) (pair_scale a).2]

private theorem drop_b (a b c d : ℕ) :
    b * link a (b - 1) c d + 2 * choose2 b * d + 2 * a * b * d + b * c * d +
      a * b * c = b * link a b c d := by
  cases b with
  | zero => simp [choose2]
  | succ b =>
      simp only [Nat.succ_sub_one, link, choose2_add]
      simp only [choose2]
      nlinarith only [congrArg (fun x => x * d) (pair_scale b).2]

private theorem drop_c (a b c d : ℕ) :
    c * link a b (c - 1) d + 2 * choose2 c * d + 2 * a * c * d + b * c * d +
      c * (choose2 a + a * b) = c * link a b c d := by
  cases c with
  | zero => simp [choose2]
  | succ c =>
      simp only [Nat.succ_sub_one, link, choose2_add]
      simp only [choose2]
      nlinarith only [congrArg (fun x => x * d) (pair_scale c).2]

private theorem drop_d (a b c d : ℕ) :
    d * link a b c (d - 1) + d * (choose2 (a + b + c) + a * (b + c)) =
      d * link a b c d := by
  cases d with
  | zero => simp
  | succ d =>
      simp only [Nat.succ_sub_one, link]
      ring

theorem delete_identity (a b c d : ℕ) :
    a * link (a - 1) b c d + b * link a (b - 1) c d +
      c * link a b (c - 1) d + d * link a b c (d - 1) + 3 * link a b c d =
      (a + b + c + d) * link a b c d := by
  have he : link a b c d =
      d * (choose2 a + choose2 b + choose2 c + 2 * a * b + 2 * a * c + b * c) +
        c * (choose2 a + a * b) := by
    simp only [link, choose2_add]
    ring
  have hd := drop_d a b c d
  simp only [choose2_add] at hd
  nlinarith only [drop_a a b c d, drop_b a b c d, drop_c a b c d, hd, he]

theorem delete_bound (n : ℕ) :
    n * best n ≤ n * best (n - 1) + 3 * best n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n ≤ 1
      · have hb := best_bound n
        interval_cases n <;> norm_num [choose3, choose2] at hb <;> simp [hb]
      obtain ⟨a, b, c, d, ht, hd, hl, he⟩ := best_witness n (by omega)
      have ha : a * (link (a - 1) b c d + best d) ≤ a * best (n - 1) := by
        by_cases h : a = 0
        · simp [h]
        rw [show n - 1 = (a - 1) + b + c + d by omega]
        exact Nat.mul_le_mul_left _ (extended_step _ _ _ _)
      have hb : b * (link a (b - 1) c d + best d) ≤ b * best (n - 1) := by
        by_cases h : b = 0
        · simp [h]
        rw [show n - 1 = a + (b - 1) + c + d by omega]
        exact Nat.mul_le_mul_left _ (extended_step _ _ _ _)
      have hc : c * (link a b (c - 1) d + best d) ≤ c * best (n - 1) := by
        by_cases h : c = 0
        · simp [h]
        rw [show n - 1 = a + b + (c - 1) + d by omega]
        exact Nat.mul_le_mul_left _ (extended_step _ _ _ _)
      have h₄ : d * (link a b c (d - 1) + best (d - 1)) ≤ d * best (n - 1) := by
        rw [show n - 1 = a + b + c + (d - 1) by omega]
        exact Nat.mul_le_mul_left _ (extended_step _ _ _ _)
      rw [he]
      have hi := ih d hl
      subst n
      nlinarith only [ha, hb, hc, h₄, hi, delete_identity a b c d]

end FullTripletDP
