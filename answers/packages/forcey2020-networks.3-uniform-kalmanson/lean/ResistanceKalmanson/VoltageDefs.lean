module

public import ResistanceKalmanson.Defs

@[expose] public section

noncomputable section

namespace ResistanceKalmanson

variable {V : Type*} {n : ℕ}

/-- Encountering the positions in this order around the circle. -/
def Turn (i j k l : Fin n) : Prop :=
  (i < j ∧ j < k ∧ k < l) ∨ (j < k ∧ k < l ∧ l < i) ∨
  (k < l ∧ l < i ∧ i < j) ∨ (l < i ∧ i < j ∧ j < k)

/-- A terminal row with the source included and the sink excluded.
The threshold is the voltage difference at a terminal position. -/
def shore (D : V → V → ℝ) (t : Fin n → V) (i j z : Fin n) : Set (Fin n) :=
  {x | x = i ∨ (x ≠ j ∧ D (t i) (t x) - D (t j) (t x) ≤
    D (t i) (t z) - D (t j) (t z))}

/-- After cutting at the sink the row has no gap. -/
def BlockAt (j : Fin n) (S : Set (Fin n)) : Prop :=
  ∀ x y z, Turn j x y z → x ∈ S → z ∈ S → y ∈ S

def VoltageRows (D : V → V → ℝ) (t : Fin n → V) : Prop :=
  ∀ i j, i ≠ j → ∀ z, BlockAt j (shore D t i j z)

/-- An alternating quartet is precisely an obstruction to circularity. -/
def Circular (S : Set (Fin n)) : Prop :=
  ∀ i j k l, Turn i j k l → i ∉ S → j ∈ S → k ∉ S → l ∉ S

/-- Collect all rows before searching for a single permutation of the terminals. -/
def FitsRows (D : V → V → ℝ) (t : Fin n → V) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ∀ z, Circular (σ ⁻¹' shore D t i j z)

/-- Complement rows that contain the anchor. -/
def away (a : Fin n) (S : Set (Fin n)) : Set (Fin n) :=
  {x | (x ∈ S ↔ a ∉ S)}

def Consecutive (S : Set (Fin n)) : Prop :=
  ∀ x y z, x < y → y < z → x ∈ S → z ∈ S → y ∈ S

end ResistanceKalmanson
