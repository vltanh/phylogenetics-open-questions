module

public import MigrationCounts.Root

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem lose_gain (x : Counts D) (i : Tag D) : lose (gain x i) i = x := by
  funext j
  by_cases he : j = i <;> simp [lose, gain, he]

omit [Fintype D] in
theorem gain_comm (x : Counts D) (i j : Tag D) :
    gain (gain x i) j = gain (gain x j) i := by
  funext k
  unfold gain
  split_ifs <;> rfl

omit [Fintype D] in
theorem lose_comm (x : Counts D) (i j : Tag D) (hi : 0 < x i) :
    lose (gain x j) i = gain (lose x i) j := by
  funext k
  by_cases h : k = i
  · subst k
    by_cases he : i = j
    · subst j
      simp [lose, gain, Nat.sub_add_cancel hi]
    · simp [lose, gain, he]
  · simp [lose, gain, h]

omit [Fintype D] in
theorem move_comm (x : Counts D) (i j : Tag D) (hi : 0 < x i) (d : D) :
    move (gain x j) i d = gain (move x i d) j := by
  rw [move, move, lose_comm x i j hi, gain_comm]

theorem row_gain (R : Rates D) (f : Payoff D) (x : Counts D)
    (i j : Tag D) (hi : 0 < x i) :
    rowGenerator R (gain x j) i f =
      rowGenerator R x i (fun y => f (gain y j)) +
        (if i = j then R.coal i.1 / 2 * f x else 0) -
        (if i.1 = j.1 then R.coal i.1 / 2 * f (gain x j) else 0) := by
  have he : ((x i - 1 : ℕ) : ℝ) + 1 = x i := by exact_mod_cast Nat.sub_add_cancel hi
  have hs : (x i : ℝ) = ((x i - 1 : ℕ) : ℝ) + 1 := he.symm
  have h₁ : release R (gain x j) i = release R x i + if i = j then R.coal i.1 / 2 else 0 := by
    by_cases h : i = j
    · simp only [release, gain, h, ↓reduceIte, Nat.add_sub_cancel]
      subst j
      rw [hs]
      ring
    · simp [release, gain, h]
  have h₂ : rowRate R (gain x j) i = rowRate R x i + if i.1 = j.1 then R.coal i.1 / 2 else 0 := by
    unfold rowRate
    rw [h₁]
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,e⟩
    by_cases h : a = c
    · subst c
      cases b <;> cases e <;> simp [killed, other, gain] <;> ring
    · simp [killed, other, gain, h]
  unfold rowGenerator
  rw [h₂]
  unfold proposals
  simp only [move_comm x i j hi, h₁]
  by_cases heq : i = j
  · subst j
    rw [lose_gain, ← lose_comm _ _ _ hi, lose_gain]
    simp only [↓reduceIte]
    ring
  · rw [lose_comm _ _ _ hi]
    simp only [heq, ↓reduceIte]
    split <;> ring

end MigrationCounts
