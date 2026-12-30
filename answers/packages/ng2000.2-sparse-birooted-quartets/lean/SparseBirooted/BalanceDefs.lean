module

public import SparseBirooted.CoreDefs

@[expose] public section

namespace SparseBirooted

variable {α : Type}

abbrev Expanded (α : Type) := α ⊕ (Nat × Bool × Fin 3)

def tip (i : Nat) (side : Bool) (j : Fin 3) : Expanded α := .inr (i,side,j)

def fanLabels (L : List (Expanded α)) (i : Nat) (b : Bool) : List (Expanded α) :=
  tip i b 0 :: tip i b 1 :: tip i b 2 :: L

def fan (w : α) (i : Nat) (b : Bool) : Quartet (Expanded α) :=
  ⟨.inl w, tip i b 0, tip i b 1, tip i b 2⟩

def balancedTaxa (L : List α) : Nat → List (Expanded α)
  | 0 => L.map Sum.inl
  | i+1 => fanLabels (fanLabels (balancedTaxa L i) i false) i true

def balancedInput (Q : List (Quartet α)) (x y : α) : Nat → List (Quartet (Expanded α))
  | 0 => Q.map (Quartet.map Sum.inl)
  | i+1 => fan y i true :: fan x i false :: balancedInput Q x y i

def singleCover (Q : List (Quartet α)) (x y : α) : Prop :=
  ∀ q ∈ Q, (q.Uses x ∨ q.Uses y) ∧ ¬ (q.Uses x ∧ q.Uses y)

def ambient (Q : List (Quartet α)) : List (Quartet (Padded α)) :=
  Q.map (Quartet.map Sum.inl)

end SparseBirooted
