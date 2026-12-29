module

public import WidthIncrease.Defs
import all WidthIncrease.Defs

public noncomputable section
namespace WidthIncrease

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [Tree.size]; omega

theorem Tree.height_pos (t : Tree) (ht : 2 ≤ t.size) : 0 < t.height := by
  cases t <;> simp [Tree.size, Tree.height] at *

theorem Tree.level_le_size (t : Tree) (d : ℕ) : t.level d ≤ t.size := by
  induction t generalizing d with
  | leaf => cases d <;> simp [Tree.level, Tree.size]
  | fork l r hl hr =>
      cases d with
      | zero => simpa [Tree.level] using Nat.succ_le_of_lt (Tree.size_pos (.fork l r))
      | succ d => exact Nat.add_le_add (hl d) (hr d)

theorem Tree.width_le_size (t : Tree) : t.width ≤ t.size := by
  apply Finset.sup_le
  intro d _
  exact t.level_le_size d

theorem Tree.level_even (t : Tree) (d : ℕ) : ∃ k, t.level (d+1) = 2*k := by
  induction d generalizing t with
  | zero =>
      cases t with
      | leaf => exact ⟨0, rfl⟩
      | fork l r => exact ⟨1, by simp [Tree.level]⟩
  | succ d ih =>
      cases t with
      | leaf => exact ⟨0, rfl⟩
      | fork l r =>
          obtain ⟨a, ha⟩ := ih l
          obtain ⟨b, hb⟩ := ih r
          exact ⟨a+b, by simp [Tree.level, ha, hb, Nat.mul_add]⟩

theorem Tree.level_succ_le (t : Tree) (d : ℕ) : t.level (d+1) ≤ 2*t.level d := by
  induction t generalizing d with
  | leaf => cases d <;> simp [Tree.level]
  | fork l r hl hr =>
      cases d with
      | zero => simp [Tree.level]
      | succ d => simpa only [Tree.level, Nat.mul_add] using Nat.add_le_add (hl d) (hr d)

theorem Tree.gain_pos (t : Tree) (ht : 2 ≤ t.size) : 1 ≤ t.gain := by
  have hp := t.height_pos ht
  have h : t.level 1 - t.level 0 ≤ t.gain :=
    Finset.le_sup (f := fun i => t.level (i+1) - t.level i) (Finset.mem_range.mpr hp)
  cases t with
  | leaf => simp [Tree.size] at ht
  | fork l r => simpa [Tree.level] using h

theorem signed_gain (t : Tree) (ht : 2 ≤ t.size) :
    (∃ j < t.height, (t.gain : ℤ) = (t.level (j+1) : ℤ) - t.level j) ∧
    (∀ j < t.height, (t.level (j+1) : ℤ) - t.level j ≤ t.gain) := by
  have hp := t.height_pos ht
  have hg := t.gain_pos ht
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_range.mpr hp⟩
    (fun i => t.level (i+1) - t.level i)
  change t.gain = t.level (j+1) - t.level j at he
  constructor
  · refine ⟨j, Finset.mem_range.mp hj, ?_⟩
    rw [he, Nat.cast_sub (by omega)]
  · intro k hk
    have hb : t.level (k+1) - t.level k ≤ t.gain :=
      Finset.le_sup (f := fun i => t.level (i+1) - t.level i) (Finset.mem_range.mpr hk)
    omega

theorem support (t : Tree) (ht : 2 ≤ t.size) :
    1 ≤ t.gain ∧ t.gain ≤ t.size/2 ∧ (t.gain = 1 ∨ 2 ∣ t.gain) := by
  have hp := t.gain_pos ht
  obtain ⟨⟨j, _, hj⟩, _⟩ := signed_gain t ht
  have hnext := t.level_succ_le j
  have hsize := t.level_le_size (j+1)
  refine ⟨hp, by omega, ?_⟩
  cases j with
  | zero =>
      left
      cases t with
      | leaf => simp [Tree.size] at ht
      | fork l r => simpa [Tree.level] using hj
  | succ d =>
      right
      obtain ⟨a, ha⟩ := t.level_even d
      obtain ⟨b, hb⟩ := t.level_even (d+1)
      exact ⟨b-a, by omega⟩

theorem width_le_height_gain (t : Tree) :
    t.width - 1 ≤ t.height * t.gain := by
  have hlevel : ∀ d ≤ t.height, t.level d ≤ 1 + d * t.gain := by
    intro d
    induction d with
    | zero => simp [Tree.level]
    | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep : t.level (d+1) - t.level d ≤ t.gain :=
          Finset.le_sup (f := fun i => t.level (i+1) - t.level i)
            (Finset.mem_range.mpr (by omega))
        rw [Nat.add_mul]
        omega
  have hwidth : t.width ≤ 1+t.height*t.gain := by
    apply Finset.sup_le
    intro d hd
    have hh := Finset.mem_range.mp hd
    exact (hlevel d (by omega)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  omega

end WidthIncrease
