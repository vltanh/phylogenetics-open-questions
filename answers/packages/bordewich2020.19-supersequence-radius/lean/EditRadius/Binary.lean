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
  sorry

theorem blocks_length (r : ℕ) (f : ℕ → Bool) (n : ℕ) :
    (blocks r f n).length = n*(4*r+1) := by
  sorry

theorem blocks_inside (r : ℕ) (f : ℕ → Bool) (n : ℕ) : inside {0,1} (blocks r f n) := by
  sorry

theorem blocks_slice (r : ℕ) (f : ℕ → Bool) {j n : ℕ} (hj : j < n) :
    sl (blocks r f n) (j*(4*r+1)) ((j+1)*(4*r+1)) = panel r (f j) := by
  sorry

end EditRadius
