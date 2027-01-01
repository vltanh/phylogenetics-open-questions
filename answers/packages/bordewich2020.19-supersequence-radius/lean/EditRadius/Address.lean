module

public import EditRadius.Segments

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem seg_min {W : Word} {r i k : ℕ}
    (h : k = finalSeg W r ∨ i < edge W r (k+1)) : seg W r i ≤ k := by
  unfold seg
  exact Nat.sInf_le h

theorem seg_spec (W : Word) (r i : ℕ) :
    seg W r i = finalSeg W r ∨ i < edge W r (seg W r i+1) := by
  exact Nat.sInf_mem (s := {k | k = finalSeg W r ∨ i < edge W r (k+1)})
    ⟨finalSeg W r, Or.inl rfl⟩

theorem seg_le (W : Word) (r i : ℕ) : seg W r i ≤ finalSeg W r := by
  exact seg_min (Or.inl rfl)

theorem seg_mono (W : Word) (r : ℕ) : Monotone (seg W r) := by
  intro i j h
  exact seg_min ((seg_spec W r j).imp_right (lt_of_le_of_lt h))

theorem seg_first (W : Word) (r i : ℕ) : edge W r (seg W r i) ≤ i := by
  cases eq : seg W r i with
  | zero => exact Nat.zero_le _
  | succ k =>
    by_contra! lt
    have bound : seg W r i ≤ k := seg_min (Or.inr lt)
    omega

theorem seg_last {W : Word} {r i : ℕ} (h : i ≤ W.length) :
    i ≤ edge W r (seg W r i+1) := by
  rcases seg_spec W r i with eq | lt
  · rw [eq, edge_last]
    exact h
  exact lt.le

theorem seg_bound {W : Word} {r i k : ℕ} (h : seg W r i < k)
    (hk : k ≤ finalSeg W r) : i < edge W r k := by
  have lt := (seg_spec W r i).resolve_left (h.trans_le hk).ne
  exact lt.trans_le (edge_mono W r h)

theorem edge_dist {W : Word} {r i j : ℕ} (hi : i ≤ j) (hj : j ≤ finalSeg W r) :
    edge W r i + (j-i) * B r ≤ edge W r j := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [show j+1-i = (j-i).succ by omega, Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (edge_step hj)

theorem seg_at {W : Word} {r i k : ℕ} (hl : edge W r k ≤ i)
    (hr : i < edge W r (k+1)) (hk : k ≤ finalSeg W r) : seg W r i = k := by
  exact le_antisymm (seg_min (Or.inr hr)) (le_of_not_gt fun h => hl.not_gt (seg_bound h hk))

end EditRadius
