module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace SparseBirooted

namespace Order

variable {α : Type} {m : Nat}

abbrev Signed (α : Type) := α × Bool

structure Clause (α : Type) where
  a : Signed α
  b : Signed α
  c : Signed α

def readLit (f : α → Bool) (j : Signed α) : Bool :=
  if j.2 then f j.1 else !(f j.1)

def accepts (Q : Fin m → Clause α) (f : α → Bool) : Prop :=
  ∀ i, readLit f (Q i).a = true ∨ readLit f (Q i).b = true ∨ readLit f (Q i).c = true

abbrev Atom (α : Type) (m : Nat) := α ⊕ Option (Fin m)

inductive Point (α : Type) (m : Nat)
  | origin
  | anchor (v : Atom α m) (positive : Bool)
  | port (i : Fin m) (row : Bool) (column : Fin 3)
  deriving DecidableEq

abbrev OrderTriple (α : Type) (m : Nat) := Point α m × Point α m × Point α m

def between (a b c : Int) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

def realizes (B : List (OrderTriple α m)) (r : Point α m → Int) : Prop :=
  ∀ t ∈ B, between (r t.1) (r t.2.1) (r t.2.2)

def liftLit (t : Signed α) : Signed (Atom α m) := (.inl t.1,t.2)

def row (q : Clause α) (i : Fin m) (b : Bool) : Fin 3 → Signed (Atom α m) :=
  fun j => if b then
      if j = 0 then (.inr (some i),false) else if j = 1 then liftLit q.c else (.inr none,true)
    else if j = 0 then liftLit q.a else if j = 1 then liftLit q.b else (.inr (some i),true)

def arm (i : Fin m) (b : Bool) (j : Fin 3) (t : Signed (Atom α m)) :
    List (OrderTriple α m) :=
  [(.anchor t.1 true,.origin,.anchor t.1 false),
    (.anchor t.1 (if j = 1 then !t.2 else t.2), .port i b j, .origin)]

def encodeRow (q : Clause α) (i : Fin m) (b : Bool) : List (OrderTriple α m) :=
  (.port i b 0,.port i b 1,.port i b 2) ::
  (List.finRange 3).flatMap (fun j => arm i b j (row q i b j))

def encode (Q : Fin m → Clause α) : List (OrderTriple α m) :=
  (List.finRange m).flatMap (fun i => encodeRow (Q i) i false ++ encodeRow (Q i) i true)

def distinct (t : OrderTriple α m) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def labels (B : List (OrderTriple α m)) :=
  B.flatMap (fun t => [t.1,t.2.1,t.2.2])

end Order

end SparseBirooted
