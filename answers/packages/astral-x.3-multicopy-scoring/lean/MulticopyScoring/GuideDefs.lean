module

public import MulticopyScoring.TreeDefs

@[expose] public section

noncomputable section
open Finset

namespace MulticopyScoringDraft

inductive Guide (S : Type*) where
  | empty : Guide S
  | tip : S → Guide S
  | join : Guide S → Guide S → Guide S

variable {S : Type*} [DecidableEq S]

def members : Guide S → Finset S
  | .empty => ∅
  | .tip s => {s}
  | .join l r => members l ∪ members r

def proper : Guide S → Prop
  | .empty => True
  | .tip _ => True
  | .join l r => proper l ∧ proper r ∧ (members l).Nonempty ∧ (members r).Nonempty ∧
      Disjoint (members l) (members r)

def splice : Guide S → Guide S → Guide S
  | .empty, r => r
  | l, .empty => l
  | l, r => .join l r

def prune : Family S → Finset S → Guide S
  | .leaf s, seen => if s ∈ seen then .empty else .tip s
  | .node _ l r, seen => splice (prune l seen) (prune r (seen ∪ names l))

def extra : List S → Guide S
  | [] => .empty
  | s :: xs => splice (.tip s) (extra xs)

def guide (t : Family S) (missing : List S) : Guide S :=
  splice (prune t ∅) (extra missing)

def displays (A B : Finset S) : Guide S → Prop
  | .empty => False
  | .tip _ => False
  | .join l r => (members l = A ∧ members r = B) ∨ displays A B l ∨ displays A B r

def witnessed (A B : Finset S) : Family S → Prop
  | .leaf _ => False
  | .node flag l r => (flag = true ∧ names l = A ∧ names r = B) ∨
      witnessed A B l ∨ witnessed A B r

def candidates (X : Finset S) : Family S → List (Guide S)
  | .leaf _ => []
  | .node flag l r =>
      (if flag then [guide (.node flag l r) (X \ (names l ∪ names r)).toList] else []) ++
        (candidates X l ++ candidates X r)

end MulticopyScoringDraft
