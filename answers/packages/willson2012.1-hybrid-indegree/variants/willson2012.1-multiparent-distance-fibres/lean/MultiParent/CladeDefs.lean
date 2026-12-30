module

public import MultiParent.TreeDefs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

/-- Clades with a common descendant are nested. -/
def Laminar (F : Finset (Finset I)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → A ⊆ B ∨ B ⊆ A

def shared (F : Finset (Finset I)) (w : Finset I → ℝ) (i j : I) : ℝ :=
  ∑ A ∈ F, if i ∈ A ∧ j ∈ A then w A else 0

def cladeCore (F : Finset (Finset I)) (w : Finset I → ℝ) : Core I :=
  ⟨(fun i => shared F w i i),
    (fun i j => shared F w i i + shared F w j j - 2 * shared F w i j)⟩

end

end MultiParent
