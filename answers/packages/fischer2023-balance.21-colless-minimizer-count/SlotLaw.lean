import NewtonCounts
import SlotCounts

namespace CollessCounts

open Finset

noncomputable abbrev slotSeq (s h : ℕ) : ℚ := slotCount h s

private theorem rational_pair_count (x : ℕ) :
    ((x+1).choose 2 : ℚ) = (1/2:ℚ)*((x:ℚ)*x+x) := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    rw [show (x+1+1).choose 2 = (x+1).choose 1 + (x+1).choose 2 from Nat.choose_succ_succ _ _,
      Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private theorem strict_term (h s a : ℕ) (ha : a < s-a) :
    splitTerm slotSeq a (s-a) h =
      ((if acceptedSplit s a then slotCount h a * slotCount h (s-a) else 0 : ℕ) : ℚ) := by
  have e : a+(s-a)=s := by omega
  by_cases accept : acceptedSplit s a
  · simp [splitTerm,slotSeq,min_eq_left ha.le,e,ha.ne,accept,acceptedSplit] at *
  · simp [splitTerm,slotSeq,min_eq_left ha.le,e,ha.ne,accept,acceptedSplit] at *

private theorem equal_term (h a : ℕ) :
    splitTerm slotSeq a a h = ((slotCount h a+1).choose 2 : ℚ) := by
  have en : digitTotal a + digitTotal a + min a a = digitTotal (a+a) := by
    rw [min_self,show a+a=2*a by omega,digitTotal_even]; omega
  rw [rational_pair_count]
  unfold splitTerm
  rw [if_pos en,if_pos rfl]
  rfl

/-- Sum with the one-sided branch explicitly present, now with rational coefficients. -/
theorem slotSeq_step (h s : ℕ) : slotSeq s (h+1) =
    ∑ a ∈ range (s/2+1), splitTerm slotSeq a (s-a) h := by
  unfold slotSeq
  rw [slotCount_step]
  push_cast
  by_cases even : s%2=0
  · rw [show (s+1)/2=s/2 by omega,if_pos even,Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      have small := mem_range.mp ha
      simpa only [Nat.cast_ite,Nat.cast_mul,Nat.cast_zero] using
        (strict_term h s a (by omega)).symm
    · rw [show s-s/2=s/2 by omega,← equal_term]
  · rw [show (s+1)/2=s/2+1 by omega,if_neg even]
    simp only [Nat.cast_zero,add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    have small := mem_range.mp ha
    simpa only [Nat.cast_ite,Nat.cast_mul,Nat.cast_zero] using
      (strict_term h s a (by omega)).symm

@[simp] theorem slotCount_one (h : ℕ) : slotCount h 1 = 1 := by
  induction h with
  | zero => simp [slotCount_base]
  | succ h ih => rw [slotCount_step]; simp [acceptedSplit,ih]

theorem slotLaw : CountLaw slotSeq := by
  constructor
  · funext h; simp [slotSeq]
  · intro s hs
    funext h
    change slotSeq s (h+1) - slotSeq s h = _
    rw [slotSeq_step,Finset.sum_range_succ']
    have beginTerm : splitTerm slotSeq 0 (s-0) h = slotSeq s h := by
      rw [strict_term h s 0 (by omega)]
      simp [acceptedSplit,slotSeq]
    rw [beginTerm]
    simp [Finset.sum_apply]

end CollessCounts
