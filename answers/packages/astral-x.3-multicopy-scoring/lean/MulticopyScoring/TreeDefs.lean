module

public import MulticopyScoring.Model

@[expose] public section

noncomputable section
open Finset

namespace MulticopyScoringDraft

inductive Family (S : Type*) where
  | leaf (name : S)
  | node (speciation : Bool) (left right : Family S)

abbrev Paint (S : Type*) := S → Fin 3
abbrev Row := Fin 3 → ℕ

variable {S : Type*} [DecidableEq S]

def names : Family S → Finset S
  | .leaf s => {s}
  | .node _ l r => names l ∪ names r

def tips : Family S → ℕ
  | .leaf _ => 1
  | .node _ l r => tips l + tips r

def visits (s : S) : Family S → ℕ
  | .leaf x => if x = s then 1 else 0
  | .node _ l r => visits s l + visits s r

def valid : Family S → Prop
  | .leaf _ => True
  | .node flag l r => valid l ∧ valid r ∧ (flag = true → Disjoint (names l) (names r))

def correction (l r : Family S) : Finset S := names l ∩ names r

def corrections : Family S → ℕ
  | .leaf _ => 0
  | .node _ l r => corrections l + corrections r + (correction l r).card

def negative (s : S) : Family S → ℕ
  | .leaf _ => 0
  | .node _ l r => negative s l + negative s r + if s ∈ correction l r then 1 else 0

def signedSum {A : Type*} [AddCommGroup A] (f : S → A) : Family S → A
  | .leaf s => f s
  | .node _ l r => signedSum f l + signedSum f r - ∑ s ∈ correction l r, f s

def inside (c : Paint S) (t : Family S) : Row :=
  fun i => (signedSum (fun s => if c s = i then (1 : ℤ) else 0) t).toNat

def checkTags : Family S → Prop
  | .leaf _ => True
  | .node flag l r => checkTags l ∧ checkTags r ∧ (flag = true →
      signedSum (fun _ => (1 : ℤ)) (.node flag l r) =
      signedSum (fun _ => (1 : ℤ)) l + signedSum (fun _ => (1 : ℤ)) r)

def colors (W : Finset S) (c : Paint S) (i : Fin 3) : Finset S :=
  W.filter (fun s => c s = i)

abbrev Task := Fin 3 × Fin 3 × Fin 3

def slots (A B C : Finset S) (c : Paint S) (p : Task) :
    Finset (Finset S × S × S) :=
  powersetCard 2 (colors A c p.1) ×ˢ colors B c p.2.1 ×ˢ colors C c p.2.2

def selected (A B C : Finset S) (c : Paint S) (J : Finset Task) :=
  J.sigma (fun p => slots A B C c p)

def classes (A B C : Finset S) (c : Paint S) : ℕ :=
  (selected A B B c (Assignments.filter (fun p => p.2.1 < p.2.2))).card +
  ((selected A B C c Assignments).card + (selected B A C c Assignments).card)

def explicitScore (c : Paint S) : Family S → Finset S → ℕ
  | .leaf _, _ => 0
  | .node flag l r, E =>
      (if flag then classes (names l) (names r) E c else 0) +
      explicitScore c l (ExteriorUpdate flag E (names r)) +
      explicitScore c r (ExteriorUpdate flag E (names l))

def push (flag : Bool) (outer sibling : Row) : Row :=
  fun i => outer i + if flag then sibling i else 0

def batch (c : Paint S) : Family S → Row → ℕ
  | .leaf _, _ => 0
  | .node flag l r, E =>
      (if flag then LocalWeight (inside c l) (inside c r) E else 0) +
      batch c l (push flag E (inside c r)) +
      batch c r (push flag E (inside c l))

def exactWeight (forest : List (Family S)) (c : Paint S) : ℕ :=
  (forest.map (fun t => explicitScore c t ∅)).sum

def packedWeight (forest : List (Family S)) (c : Paint S) : ℕ :=
  (forest.map (fun t => batch c t 0)).sum

end MulticopyScoringDraft
