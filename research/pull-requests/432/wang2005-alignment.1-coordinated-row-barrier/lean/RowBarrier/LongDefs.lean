module

public import RowBarrier.Defs

@[expose] public section

-- BEGIN SHARED LONG DEFINITIONS
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A homopolymer row is its finite set of residue-column positions, in increasing
order. Equal cardinality L means the ungapped row is exactly A^L or B^L. -/
def HasLength (L : ℕ) (a : α → Finset ℕ) : Prop := ∀ i, (a i).card = L

def samePair (g : ℚ) (S T : Finset ℕ) : ℚ :=
  g * ((S \ T).card + (T \ S).card : ℚ)

def crossPair (g d : ℚ) (S T : Finset ℕ) : ℚ :=
  d * ((S ∩ T).card : ℚ) + samePair g S T

def withinScore (g : ℚ) (a : α → Finset ℕ) : ℚ :=
  (∑ z ∈ pairs α α, samePair g (a z.1) (a z.2)) / 2

/-- Actual sum of per-column symbol costs over every unordered pair of rows. -/
def homScore (g d : ℚ) (a : α → Finset ℕ) (b : β → Finset ℕ) : ℚ :=
  withinScore g a + withinScore g b + ∑ z ∈ pairs α β, crossPair g d (a z.1) (b z.2)

def homMatched (a : α → Finset ℕ) (b : β → Finset ℕ) : ℚ :=
  ∑ z ∈ pairs α β, ((a z.1 ∩ b z.2).card : ℚ)

def displacement (a : α → Finset ℕ) (P : Finset ℕ) : ℚ :=
  ∑ i, ((a i \ P).card : ℚ)

def changedRows (a : α → Finset ℕ) (P : Finset ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i ≠ P)

def frozenRows (a : α → Finset ℕ) (P : Finset ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i = P)

def rowChanges (a : α → Finset ℕ) (b : β → Finset ℕ) (P Q : Finset ℕ) : ℕ :=
  (changedRows a P).card + (changedRows b Q).card

def blockTransfer (S : Finset α) (P Q : Finset ℕ) (i : α) : Finset ℕ :=
  if i ∈ S then Q else P

def homAttainable (g d : ℚ) (L : ℕ) (P Q : Finset ℕ) (k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → Finset ℕ) (b : β → Finset ℕ),
    HasLength L a ∧ HasLength L b ∧ rowChanges a b P Q ≤ k ∧ homScore g d a b = v}

/-- Literal frozen-profile preservation after deleting selected rows and all-gap
columns: surviving A rows share all L columns, surviving B rows share all L
columns, and every surviving A residue precedes every surviving B residue.
Empty surviving classes impose no conditions. Absolute column coordinates are
not fixed, so arbitrary global gap-column insertion is included. -/
def FrozenProfile (k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ) : Prop :=
  ∃ (S : Finset α) (T : Finset β), S.card + T.card ≤ k ∧
    (∀ i j, i ∉ S → j ∉ S → a i = a j) ∧
    (∀ i j, i ∉ T → j ∉ T → b i = b j) ∧
    (∀ i j, i ∉ S → j ∉ T → ∀ u ∈ a i, ∀ v ∈ b j, u < v)

def fullAttainable (g d : ℚ) (L k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → Finset ℕ) (b : β → Finset ℕ),
    HasLength L a ∧ HasLength L b ∧ FrozenProfile k a b ∧ homScore g d a b = v}

end RowBarrier
-- END SHARED LONG DEFINITIONS
