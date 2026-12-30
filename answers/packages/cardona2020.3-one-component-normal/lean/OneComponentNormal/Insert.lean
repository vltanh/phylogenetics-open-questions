module

public import OneComponentNormal.ScalarDP
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OneComponentNormal.Core

open Finset

/-- Pascal's identity with a separate term for the new single label on each side. -/
theorem pascal_fork (s : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ b ∈ range (s + 1 + 1), (s + 1).choose b * f b (s + 1 - b)) =
    ∑ b ∈ range (s + 1), s.choose b * (f (b + 1) (s - b) + f b (s - b + 1)) := by
  have right : (∑ b ∈ range (s + 1), s.choose b * f b (s - b + 1)) =
      ∑ b ∈ range (s + 1), s.choose b * f b (s + 1 - b) := by
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.mp hb
    rw [show s - b + 1 = s + 1 - b by omega]
  have tail : (∑ b ∈ range (s + 1), s.choose (b + 1) * f (b + 1) (s - b)) =
      ∑ b ∈ range s, s.choose (b + 1) * f (b + 1) (s - b) := by
    rw [sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.add_sub_add_right, add_mul, mul_add,
    sum_add_distrib, right, tail, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  rw [sum_range_succ' (fun b => s.choose b * f b (s + 1 - b))]
  simp only [Nat.add_sub_add_right, Nat.choose_zero_right, one_mul, Nat.sub_zero, add_assoc]

def forkCell (o a d b c : ℕ) : ℕ :=
  ∑ l ∈ range (d + 1), d.choose l *
    ∑ r ∈ range (d - l + 1), (d - l).choose r *
      (scalarCount a (b + (d - l - r)) l * scalarCount (o - a) (c + (d - l - r)) r)

def forkTotal (o s d : ℕ) : ℕ :=
  ∑ a ∈ Ico 1 o, (o - 1).choose (a - 1) *
    ∑ b ∈ range (s + 1), s.choose b * forkCell o a d b (s - b)

theorem root_sum (o s d : ℕ) :
    scalarCount o s d = (if o = 1 ∧ s = 0 ∧ d = 0 then 1 else 0) +
      s * scalarCount o (s - 1) d + forkTotal o s d :=
  scalarCount_recurrence o s d

def InsertLaw (o : ℕ) : Prop :=
  ∀ s d, scalarCount o (s + 1) d = (2 * o + s + 2 * d - 1) * scalarCount o s d

theorem forkCell_succ (o a d b c : ℕ) (ha : 1 ≤ a) (ho : a < o)
    (L : InsertLaw a) (R : InsertLaw (o - a)) :
    forkCell o a d (b + 1) c + forkCell o a d b (c + 1) =
      (2 * o + (b + c) + 2 * d - 2) * forkCell o a d b c := by
  unfold forkCell
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  rw [← mul_add, mul_left_comm]
  refine congrArg (d.choose l * ·) ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.mp hr
  rw [← mul_add, mul_left_comm]
  refine congrArg ((d - l).choose r * ·) ?_
  let q := d - l - r
  rw [show b + 1 + q = b + q + 1 by omega, show c + 1 + q = c + q + 1 by omega,
      L (b + q) l, R (c + q) r]
  have h : (2 * o + (b + c) + 2 * d - 2) =
      (2 * a + (b + q) + 2 * l - 1) + (2 * (o - a) + (c + q) + 2 * r - 1) := by
    dsimp [q]
    omega
  rw [h]
  ring

theorem forkTotal_succ (o s d : ℕ) (ih : ∀ a < o, InsertLaw a) :
    forkTotal o (s + 1) d = (2 * o + s + 2 * d - 2) * forkTotal o s d := by
  unfold forkTotal
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp ha
  rw [pascal_fork s (forkCell o a d), mul_left_comm]
  refine congrArg ((o - 1).choose (a - 1) * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.mp hb
  rw [forkCell_succ _ _ _ _ _ h₁ h₂ (ih a h₂) (ih (o - a) (by omega)),
    Nat.add_sub_of_le (by omega : b ≤ s)]
  exact mul_left_comm _ _ _

theorem insert_law (o : ℕ) : InsertLaw o := by
  induction o using Nat.strong_induction_on with
  | ind o ih =>
    intro s d
    by_cases ho : o = 0
    · simp [ho]
    have scale (s : ℕ) (hs : s = 0 ∨
        scalarCount o s d = (2 * o + s + 2 * d - 2) * scalarCount o (s - 1) d) :
        scalarCount o (s + 1) d = (2 * o + s + 2 * d - 1) * scalarCount o s d := by
      let A := 2 * o + s + 2 * d - 2
      have head : A * ((if o = 1 ∧ s = 0 ∧ d = 0 then 1 else 0) +
          s * scalarCount o (s - 1) d) = s * scalarCount o s d := by
        rw [mul_add]
        have hb : A * (if o = 1 ∧ s = 0 ∧ d = 0 then 1 else 0) = 0 := by
          split
          · have : A = 0 := by unfold A; omega
            rw [this, zero_mul]
          · exact mul_zero _
        rw [hb, zero_add, mul_left_comm]
        rcases hs with hs | hs
        · rw [hs, zero_mul, zero_mul]
        · exact congrArg (s * ·) hs.symm
      have total : A * scalarCount o s d = s * scalarCount o s d + A * forkTotal o s d :=
        (congrArg (A * ·) (root_sum o s d)).trans (by rw [mul_add, head])
      rw [root_sum o (s + 1) d, forkTotal_succ o s d ih]
      simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, zero_add,
        Nat.add_sub_cancel]
      rw [show 2 * o + s + 2 * d - 1 = A + 1 by unfold A; omega,
        add_mul A, total]
      change (s + 1) * scalarCount o s d + A * forkTotal o s d = _
      ring
    induction s with
    | zero => exact scale _ (Or.inl rfl)
    | succ s hs =>
      apply scale
      right
      rw [Nat.succ_sub_one, show 2 * o + (s + 1) + 2 * d - 2 = 2 * o + s + 2 * d - 1 by
        omega]
      exact hs

/-- `thm:pending` Pending singles contribute a rising factorial. -/
theorem single_factor (o s d : ℕ) :
    scalarCount o s d = (2 * o + 2 * d - 1).ascFactorial s * scalarCount o 0 d := by
  by_cases ho : o = 0
  · simp [ho]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [insert_law o s d, ih, Nat.ascFactorial_succ, mul_assoc,
      show 2 * o + s + 2 * d - 1 = 2 * o + 2 * d - 1 + s by omega]

end OneComponentNormal.Core
