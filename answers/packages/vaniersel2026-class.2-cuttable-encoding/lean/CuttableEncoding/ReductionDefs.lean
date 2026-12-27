module

public import CuttableEncoding.JoinDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

namespace Smooth

variable {V X : Type} (K : Graph V) (l : X ↪ V)

def Keep (x : V) : Prop := Marked l x ∨ ¬Degree K.Adj x 2

abbrev Key := {x : V // Keep K l x}

def labels : X ↪ Key K l :=
  ⟨fun a => ⟨l a,Or.inl ⟨a,rfl⟩⟩,fun _ _ h => l.injective (congrArg Subtype.val h)⟩

def graph : Graph (Key K l) where
  Adj u v := u ≠ v ∧ (K.Adj u.val v.val ∨
    ∃ z, ¬ Keep K l z ∧ K.Adj u.val z ∧ K.Adj z v.val)
  symmetric _ _ h := by
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with e|⟨z,hz,h1,h2⟩
    · exact Or.inl (K.symmetric e)
    exact Or.inr ⟨z,hz,K.symmetric h2,K.symmetric h1⟩
  loopless _ h := h.1 rfl

def Same {W : Type} (J : Graph W) (m : X ↪ W) :=
  SameCore (graph K l).Adj (graph J m).Adj (labels K l) (labels J m)

end Smooth

end CuttableEncoding
