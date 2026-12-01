import GoodForest.Defs

namespace GoodForest
open SimpleGraph

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- Display graph of rooted stars with leaf sets `{anchor} ∪ C i`. -/
def starProfile (C : I → Finset X) : SimpleGraph (I ⊕ Option X) where
  Adj u v := match u, v with
    | .inl i, .inr none => True
    | .inl i, .inr (some x) => x ∈ C i
    | .inr none, .inl i => True
    | .inr (some x), .inl i => x ∈ C i
    | _, _ => False
  symm := by
    constructor
    rintro (i | (_ | x)) (j | (_ | y)) <;> simp_all
  loopless := by constructor; intro u; cases u <;> simp

def selectedCore (B : Finset I) : Set (I ⊕ Option X) :=
  {v | match v with | .inl i => i ∈ B | .inr _ => True}

def Covers (C : I → Finset X) (B : Finset I) : Prop :=
  ∀ x, ∃ i ∈ B, x ∈ C i

def roots : Set (I ⊕ Option X) := {v | ∃ i, v = Sum.inl i}

noncomputable def internalRoots [Fintype I] (T : SimpleGraph (I ⊕ Option X)) : Finset I :=
  by classical exact Finset.univ.filter (fun i => ¬ Leaf T (Sum.inl i))


section BinaryModel
variable {V : Type*}

def binaryDisplay (H : SimpleGraph V) (a b : I → V) : SimpleGraph (V ⊕ I) where
  Adj u v := match u, v with
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr i => x = a i ∨ x = b i
    | .inr i, .inl x => x = a i ∨ x = b i
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact False.elim h
  loopless := by
    constructor
    intro u h
    cases u
    · exact H.loopless.irrefl _ h
    · exact h

def binaryCore (B : Finset I) : Set (V ⊕ I) :=
  {v | match v with | .inl _ => True | .inr i => i ∈ B}

def linkGraph (H : SimpleGraph V) (a b : I → V) (B : Finset I) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ (x ≠ y ∧ ∃ i ∈ B,
    (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i))
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨hne, i, hi, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, i, hi, by tauto⟩
  loopless := by constructor; intro x h; rcases h with h | h; exact H.loopless.irrefl x h; exact h.1 rfl


end BinaryModel

inductive TripleVertex (I : Type*)
  | anchor
  | root (i : I)
  | cherry (i : I)
  | left (i : I)
  | right (i : I)
  deriving DecidableEq

/-- The display graph of the compatible rooted triples `(x_i y_i)|z`. -/
def tripleProfile (I : Type*) : SimpleGraph (TripleVertex I) where
  Adj u v := match u, v with
    | .anchor, .root _ => True
    | .root _, .anchor => True
    | .root i, .cherry j => i = j
    | .cherry i, .root j => i = j
    | .cherry i, .left j => i = j
    | .left i, .cherry j => i = j
    | .cherry i, .right j => i = j
    | .right i, .cherry j => i = j
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> simp_all [eq_comm]
  loopless := by constructor; intro u; cases u <;> simp

/-- The graph after deleting all triple roots, retaining isolated vertices. -/
def tripleAfter (I : Type*) : SimpleGraph (TripleVertex I) where
  Adj u v := match u, v with
    | .cherry i, .left j => i = j
    | .left i, .cherry j => i = j
    | .cherry i, .right j => i = j
    | .right i, .cherry j => i = j
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> simp_all [eq_comm]
  loopless := by constructor; intro u; cases u <;> simp

def tripleBranch (i : I) (v : TripleVertex I) : Prop :=
  match v with
  | .cherry j => j = i
  | .left j => j = i
  | .right j => j = i
  | _ => False

end GoodForest
