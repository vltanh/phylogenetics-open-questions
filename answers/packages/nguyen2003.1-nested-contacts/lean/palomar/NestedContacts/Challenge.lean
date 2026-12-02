module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace NestedContacts

abbrev Score := WithBot ℤ
abbrev Boundary := Fin 2
abbrev Move := Fin 3

def Boundary.toMove (e : Boundary) : Move := ⟨e.val, Nat.lt_trans e.isLt (by decide)⟩

inductive Block
  | empty
  | atom (source : ℕ)
  | join (left right : Block)
  | pair (left right : ℕ) (middle : Block)

structure Scores where
  matching : ℕ → ℕ → Score
  transition : Move → Move → Score
  contact : ℕ → ℕ → ℕ → ℕ → Score

def insertionCost (S : Scores) : Move → ℕ → Score
  | _, 0 => 0
  | previous, k + 1 => S.transition previous 2 + insertionCost S 2 k

def oneUnit (S : Scores) (i x y : ℕ) (e f : Boundary) : Score :=
  let matchCount := if f = 0 then 1 else 0
  if x + matchCount ≤ y then
    let length := y - x - matchCount
    let before := if length = 0 then e.toMove else 2
    insertionCost S e.toMove length + S.transition before f.toMove +
      (if f = 0 then S.matching i y else 0)
  else ⊥

def extra (S : Scores) (i k p y : ℕ) (g f : Boundary) : Score :=
  if g = 0 ∧ f = 0 then S.contact i k p y else 0

abbrev Table := ℕ → ℕ → Boundary → Boundary → Score

def compose (L R : Table) (bonus : ℕ → ℕ → Boundary → Boundary → Score) : Table :=
  fun x y e f => ((Finset.Icc x y).product (Finset.univ : Finset Boundary)).sup fun (p, g) =>
    L x p e g + R p y g f + bonus p y g f

def zeroExtra : ℕ → ℕ → Boundary → Boundary → Score := fun _ _ _ _ => 0

def table (S : Scores) : Block → Table
  | .empty => fun x y e f => if x = y ∧ e = f then 0 else ⊥
  | .atom i => oneUnit S i
  | .join left right => compose (table S left) (table S right) zeroExtra
  | .pair i k middle =>
    compose (oneUnit S i) (compose (table S middle) (oneUnit S k) zeroExtra) (extra S i k)

inductive Feasible (S : Scores) : Block → ℕ → ℕ → Boundary → Boundary → Score → Prop
  | empty (x : ℕ) (e : Boundary) : Feasible S .empty x x e e 0
  | atom (i x y : ℕ) (e f : Boundary) (h : oneUnit S i x y e f ≠ ⊥) :
    Feasible S (.atom i) x y e f (oneUnit S i x y e f)
  | join {L R : Block} {x p y : ℕ} {e g f : Boundary} {l r : Score}
    (hl : Feasible S L x p e g l) (hr : Feasible S R p y g f r) :
    Feasible S (.join L R) x y e f (l + r)
  | pair {i k x p q y : ℕ} {J : Block} {e g h f : Boundary} {v : Score}
    (hl : oneUnit S i x p e g ≠ ⊥) (hm : Feasible S J p q g h v)
    (hr : oneUnit S k q y h f ≠ ⊥) (hb : extra S i k p y g f ≠ ⊥) :
    Feasible S (.pair i k J) x y e f
      (oneUnit S i x p e g + v + oneUnit S k q y h f + extra S i k p y g f)

structure StarRow (A : Type*) (m : ℕ) where
  paired : Fin m → Option A
  before : Fin (m + 1) → List A

abbrev Column (A : Type*) (n : ℕ) := Option ℕ × (Fin n → Option A)

def star {A : Type*} {n m : ℕ} (r : Fin n → StarRow A m) : List (Column A n) :=
  (List.finRange (m + 1)).flatMap fun slot =>
    let inserted := (List.finRange n).flatMap fun who =>
      ((r who).before slot).map fun a => (none, fun j => if j = who then some a else none)
    inserted ++ if h : slot.val < m then
      [(some slot.val, fun j => (r j).paired ⟨slot.val, h⟩)] else []

def projection {A : Type*} {n : ℕ} (columns : List (Column A n)) (j : Fin n) :
    List (Option ℕ × Option A) :=
  (columns.map fun (x, row) => (x, row j)).filter fun (x, y) => !(x.isNone && y.isNone)

def rowPairs {A : Type*} {m : ℕ} (r : StarRow A m) : List (Option ℕ × Option A) :=
  (List.finRange (m + 1)).flatMap fun slot =>
    ((r.before slot).map fun a => (none, some a)) ++
      if h : slot.val < m then [(some slot.val, r.paired ⟨slot.val, h⟩)] else []

end NestedContacts
-- END SHARED DEFINITIONS

namespace NestedContactsChallenge

open NestedContacts

theorem table_upper (S : Scores) (B : Block) (x y : ℕ) (e f : Boundary)
    (v : Score) (h : Feasible S B x y e f v) :
    v ≤ table S B x y e f := by
  sorry

theorem table_attains (S : Scores) (B : Block) (x y : ℕ) (e f : Boundary)
    (h : table S B x y e f ≠ ⊥) :
    Feasible S B x y e f (table S B x y e f) := by
  sorry

theorem star_projects {A : Type*} {n m : ℕ} (r : Fin n → StarRow A m) (j : Fin n) :
    projection (star r) j = rowPairs (r j) := by
  sorry

end NestedContactsChallenge
