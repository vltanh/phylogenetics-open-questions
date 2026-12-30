module

public import GreedyTrace.Partition

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

def sideTotal (n : ℕ) (right : Bool) (R : Finset ℕ) : ℤ :=
  ∑ i ∈ side right R, matchWeight n i

lemma total_filter (n : ℕ) (right : Bool) (R : Finset ℕ) :
    sideTotal n right R = ∑ i ∈ R, if i % 2 = right.toNat then matchWeight n i else 0 := by
  rw [← sum_filter]
  cases right <;> rfl

lemma total_next (n k r : ℕ) (right : Bool) :
    sideTotal n right (Ico k (k + r + 1)) =
      (if (k + r) % 2 = right.toNat then matchWeight n (k+r) else 0) +
      sideTotal n right (Ico k (k + r)) := by
  rw [total_filter, total_filter, Nat.Ico_succ_right_eq_insert_Ico (by omega),
    sum_insert (by simp)]

lemma total_even (n k m : ℕ) (right : Bool) :
    sideTotal n right (Ico k (k + 2*m)) =
      (m : ℤ) * (3 * n + k + m + if k % 2 = right.toNat then 0 else 1) := by
  have hb : right.toNat ≤ 1 := by cases right <;> decide
  induction m with
  | zero => simp [total_filter]
  | succ m ih =>
    rw [show k + 2 * (m+1) = k + (2*m+1) + 1 by omega, total_next, ← add_assoc,
      total_next, ih]
    by_cases h : k % 2 = right.toNat
    · rw [ite_eq_left h, ite_eq_right (show (k + 2*m+1) % 2 ≠ right.toNat by omega),
        ite_eq_left (show (k + 2*m) % 2 = right.toNat by omega)]
      unfold matchWeight
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_left (show (k + 2*m+1) % 2 = right.toNat by omega),
        ite_eq_right (show (k + 2*m) % 2 ≠ right.toNat by omega)]
      unfold matchWeight
      push_cast
      ring

lemma total_odd (n k m : ℕ) (right : Bool) :
    sideTotal n right (Ico k (k + 2*m + 1)) =
      ((m : ℤ) + if k % 2 = right.toNat then 1 else 0) * (3 * n + k + m + 1) := by
  rw [total_next, total_even, show (k + 2*m) % 2 = k % 2 by omega]
  unfold matchWeight
  push_cast
  split <;> ring

lemma best_even (n k m : ℕ) (h : k + 2*m = n) :
    bestJoint n (Ico k n) = bestValue n (2*m) := by
  have hf := total_even n k m false
  have ht := total_even n k m true
  rw [h] at hf ht
  unfold bestJoint jointValue pairValue bestValue
  unfold sideTotal at hf ht
  rw [hf, ht, Nat.card_Ico, show n - k = 2*m by omega, show (2*m + 1)/2 = m by omega]
  have he : (k : ℤ) + 2*m = n := by omega
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk|hk <;>
    norm_num [hk] <;> apply max_eq_iff.mpr
  · right
    constructor <;> nlinarith [congrArg (fun t => (m : ℤ) * t) he]
  · left
    constructor <;> nlinarith [congrArg (fun t => (m : ℤ) * t) he]

lemma best_odd (n k m : ℕ) (h : k + 2*m + 1 = n) :
    bestJoint n (Ico k n) = bestValue n (2*m+1) := by
  have hf := total_odd n k m false
  have ht := total_odd n k m true
  rw [h] at hf ht
  unfold bestJoint jointValue pairValue bestValue
  unfold sideTotal at hf ht
  rw [hf, ht, Nat.card_Ico, show n - k = 2*m+1 by omega, show (2*m+1+1)/2 = m+1 by omega]
  have he : (k : ℤ) + 2*m + 1 = n := by omega
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk|hk <;>
    norm_num [hk] <;> apply max_eq_iff.mpr
  · left
    constructor <;> nlinarith [congrArg (fun t => (m : ℤ) * t) he]
  · right
    constructor <;> nlinarith [congrArg (fun t => (m : ℤ) * t) he]

theorem best_suffix {n k : ℕ} (h : k ≤ n) :
    bestJoint n (Ico k n) = bestValue n (n-k) := by
  let m := (n-k)/2
  rcases (show n - k = 2*m ∨ n-k = 2*m+1 by unfold m; omega) with he|he
  · rw [he]
    exact best_even _ _ _ (by omega)
  · rw [he]
    exact best_odd _ _ _ (by omega)

end

end GreedyTrace
