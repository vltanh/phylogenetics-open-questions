module

public import AnchoredCycle.GirthDefs

@[expose] public section

namespace AnchoredCycle.Sparse

variable {α : Type*}

def middle (a b c : ℚ) : Prop := a < b ∧ b < c ∨ c < b ∧ b < a

instance (a b c : ℚ) : Decidable (middle a b c) := by unfold middle; infer_instance

def alternate (a b c d : ℚ) : Prop := middle a b c ↔ ¬middle a d c

instance (a b c d : ℚ) : Decidable (alternate a b c d) := by unfold alternate; infer_instance

def Fits (s : Color → α → α) (F : Finset α) (f : α → ℚ) : Prop :=
  ∀ i ∈ F, middle (f (s 0 i)) (f (s 1 i)) (f (s 2 i))

def Reads (s : Color → α → α) (F : Finset α) (l : List α) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ ∀ g ∈ F, Between l (T s g)

/-- On a single cycle, b and d occupy opposite open arcs between a and c. -/
def Chord (l : List α) (a b c d : α) : Prop :=
  Between l ⟨a,b,c⟩ ↔ ¬Between l ⟨a,d,c⟩

def Stated [DecidableEq α] (s : Color → α → α) (F : Finset α) (a b c : α) : Prop :=
  ∃ i ∈ F, s 1 i = b ∧ block s i = {a,b,c}

end AnchoredCycle.Sparse
