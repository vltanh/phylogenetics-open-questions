module

public import EditRadius.Quiet
public import EditRadius.Charge

@[expose] public noncomputable section

namespace EditRadius

open Finset

abbrev Bits (r : ℕ) := Fin (r+1) → Bool

def panel (r : ℕ) (b : Bool) : Word :=
  List.replicate (2*r) 0 ++ [b.toNat] ++ List.replicate (2*r) 0

def blocks (r : ℕ) (f : ℕ → Bool) : ℕ → Word
  | 0 => []
  | i+1 => blocks r f i ++ panel r (f i)

def toBits {r : ℕ} (v : Bits r) (i : ℕ) := if h : i < r+1 then v ⟨i,h⟩ else false

def binary (r : ℕ) (v : Bits r) := blocks r (toBits v) (r+1)

theorem panel_length (r : ℕ) (x : Bool) : (panel r x).length = 4*r+1 := by
  simp [panel]
  omega

theorem blocks_length (r : ℕ) (f : ℕ → Bool) (n : ℕ) :
    (blocks r f n).length = n*(4*r+1) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, List.length_append, ih, panel_length, Nat.succ_mul n]

theorem blocks_inside (r : ℕ) (f : ℕ → Bool) (n : ℕ) : inside {0,1} (blocks r f n) := by
  induction n with
  | zero => simp [blocks, inside]
  | succ n ih =>
    rw [blocks, inside, List.forall_mem_append]
    refine ⟨ih, ?_⟩
    intro x hx
    simp [panel] at hx ⊢
    have := Bool.toNat_le (f n)
    omega

theorem blocks_slice (r : ℕ) (f : ℕ → Bool) {j n : ℕ} (hj : j < n) :
    sl (blocks r f n) (j*(4*r+1)) ((j+1)*(4*r+1)) = panel r (f j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · have bound : (j+1)*(4*r+1) ≤ (blocks r f n).length := by
        rw [blocks_length]
        exact Nat.mul_le_mul_right _ lt
      rw [blocks, sl, List.take_append_of_le_length bound]
      exact ih lt
    · rw [sl, ← blocks_length r f (j+1), List.take_length, blocks,
        ← blocks_length r f j, List.drop_left]

end EditRadius
