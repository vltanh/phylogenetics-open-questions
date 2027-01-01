module

public import EditRadius.Box

@[expose] public noncomputable section

namespace EditRadius

open Finset

def boxLeft (r a p s : ℕ) := s-2*H r-((s-2*H r-a)%p)

def boxRight (r a p t : ℕ) := t+2*H r+p-1-((t+2*H r+p-1-a)%p)

theorem big_margin (r : ℕ) : 2*D r < H r := by
  have pos : 0 < D r := by unfold D; omega
  have := Nat.le_mul_of_pos_right (D r) pos
  rw [H, sq]
  omega

private theorem round_down (a x : ℕ) {p : ℕ} (hp : 0 < p) :
    let y := x - (x-a)%p
    y ≤ x ∧ x < y+p ∧ (y-a)%p = 0 := by
  dsimp only
  have := Nat.mod_lt (x-a) hp
  refine ⟨Nat.sub_le .., by omega, ?_⟩
  rw [Nat.sub_right_comm]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod _)

theorem round_box {W : Word} {r a b p s t : ℕ} (hp : p ∈ shortPeriods W r a b)
    (hm : p = sInf (shortPeriods W r a b)) (hw : b ≤ W.length)
    (lo : a+3*H r < s) (st : s ≤ t) (hi : t+3*H r < b) :
    let i := boxLeft r a p s
    let j := boxRight r a p t
    Box W r a b p i j ∧ i+2*H r ≤ s ∧ s < i+2*H r+p ∧
      t+2*H r ≤ j ∧ j < t+2*H r+p ∧ i+H r ≤ s ∧ t < j-H r ∧
      s < i-D r+3*H r ∧ j+D r < t+3*H r := by
  obtain ⟨li, ls, zl⟩ := round_down a (s-2*H r) hp.1
  obtain ⟨rj, rt, zr⟩ := round_down a (t+2*H r+p-1) hp.1
  have := hp.1
  have := hp.2.1
  have := big_margin r
  dsimp only [boxLeft, boxRight]
  refine ⟨⟨hp, hm, hw, ?_, ?_, ?_, zl, zr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem round_same {r a p s t v w : ℕ} (lo : a+3*H r < s) (lo' : a+3*H r < v)
    (h : s ≤ t) (h' : v ≤ w) (hp : 0 < p) (same : (s-a)%p = (v-a)%p)
    (len : t-s = w-v) :
    boxLeft r a p s+v = boxLeft r a p v+s ∧
      boxRight r a p t+w = boxRight r a p w+t := by
  constructor
  · have left : (s-2*H r-a)%p = (v-2*H r-a)%p := by
      rw [Nat.sub_right_comm s, Nat.sub_right_comm v]
      exact Nat.ModEq.sub_right (by omega) (by omega) same
    have := Nat.mod_le (s-2*H r-a) p
    have := Nat.mod_le (v-2*H r-a) p
    unfold boxLeft
    omega
  · have right : (t+2*H r+p-1-a)%p = (w+2*H r+p-1-a)%p := by
      rw [show t+2*H r+p-1-a = (s-a)+(t-s+2*H r+p-1) by omega,
        show w+2*H r+p-1-a = (v-a)+(w-v+2*H r+p-1) by omega, len,
        ← Nat.mod_add_mod, same, Nat.mod_add_mod]
    have := Nat.mod_le (t+2*H r+p-1-a) p
    have := Nat.mod_le (w+2*H r+p-1-a) p
    unfold boxRight
    omega

end EditRadius
