module

public import Mathlib

@[expose] public section

namespace IndelLikelihoodFlow

inductive Label
  | conservation
  | deletion
  | insertion
  | starredConservation
  | starredDeletion
  | starredInsertion
  deriving DecidableEq, Fintype

def Label.base : Label → Label
  | .starredConservation => .conservation
  | .starredDeletion => .deletion
  | .starredInsertion => .insertion
  | u => u

def Label.starred (u : Label) : Prop := u.base ≠ u

abbrev State (m : ℕ) := Fin m → Label

structure TreeIndex (n m : ℕ) where
  root : Fin n
  parent : Fin m → Fin n
  child : Fin m → Fin n
  strictAncestor : Fin m → Fin m → Prop

def ValidColumn {n m : ℕ} (tree : TreeIndex n m) (s : State m) : Prop :=
  (∀ e f, s e = .insertion → s f = .insertion → e = f) ∧
  ∀ e, (s e).starred ↔
    (∃ f, tree.strictAncestor f e ∧ s f = .deletion) ∨
    (∃ f, f ≠ e ∧ ¬ tree.strictAncestor f e ∧ s f = .insertion)

def Emits {n m : ℕ} (tree : TreeIndex n m) (s : State m)
    (obs : Fin n → Option Bool) : Prop :=
  ValidColumn tree s ∧ ∃ output : Fin n → Bool,
    (output tree.root = true ↔ ∀ e, s e ≠ .insertion) ∧
    (∀ e, output (tree.child e) =
      if s e = .deletion then false else if s e = .insertion then true
      else output (tree.parent e)) ∧
    (∀ node value, obs node = some value → output node = value)

structure Branch where
  deletionStart : ℚ
  insertionStart : ℚ
  deletionExtension : ℚ
  insertionExtension : ℚ

def Branch.conservation (b : Branch) : ℚ :=
  (1 - b.deletionStart) * (1 - b.insertionStart)

def Branch.entry (b : Branch) (past future : Label) : ℚ :=
  if past.base ≠ past then
    if past.base = future.base then 1 else 0
  else if future.base = .conservation then
    if past = .deletion then b.deletionStart
    else if past = .insertion then b.insertionStart
    else b.conservation
  else if future.base = .deletion then
    if past = .deletion then b.deletionExtension
    else (1 - b.deletionExtension) *
      (if past = .insertion then b.insertionStart else b.conservation)
  else if past = .insertion then b.insertionExtension
  else (1 - b.insertionExtension) *
    (if past = .deletion then b.deletionStart else b.conservation)

abbrev Tables (m : ℕ) := Fin m → Label → Label → ℚ

def kernel {m : ℕ} (table : Tables m) (s t : State m) : ℚ :=
  ∏ e, table e (s e) (t e)

structure Interface (m : ℕ) where
  separate : Finset (Fin m)
  left : Finset (Fin m)
  right : Finset (Fin m)
  leftRep : State m → State m
  rightRep : State m → State m
  leftFactor : Fin m → Label → ℚ
  rightFactor : Fin m → Label → ℚ

def Interface.Factors {m : ℕ} (b : Interface m) (k : Tables m)
    (S T : Finset (State m)) : Prop :=
  (∀ e, e ∈ b.separate ∨ e ∈ b.left ∨ e ∈ b.right) ∧
  Disjoint b.separate b.left ∧ Disjoint b.separate b.right ∧ Disjoint b.left b.right ∧
  ∀ s ∈ S, ∀ t ∈ T,
    (∀ e ∈ b.separate, k e (s e) (t e) =
      b.leftFactor e (s e) * b.rightFactor e (t e)) ∧
    (∀ e ∈ b.left, k e (s e) (t e) = k e (b.leftRep s e) (t e)) ∧
    (∀ e ∈ b.right, k e (s e) (t e) = k e (s e) (b.rightRep t e))

def maskSignature {m : ℕ} (edges : Finset (Fin m)) (s : State m) : State m :=
  fun e => if e ∈ edges then s e else .conservation

def Interface.u {m : ℕ} (b : Interface m) (s : State m) : State m :=
  maskSignature b.left (b.leftRep s)

def Interface.v {m : ℕ} (b : Interface m) (t : State m) : State m :=
  maskSignature b.right (b.rightRep t)

def before {m : ℕ} (b : Interface m) (table : Tables m)
    (s : State m) (z : State m × State m) : ℚ :=
  if b.u s = z.1 then
    (∏ e ∈ b.separate, b.leftFactor e (s e)) *
      (∏ e ∈ b.right, table e (s e) (z.2 e))
  else 0

def after {m : ℕ} (b : Interface m) (table : Tables m)
    (z : State m × State m) (t : State m) : ℚ :=
  if b.v t = z.2 then
    (∏ e ∈ b.separate, b.rightFactor e (t e)) *
      (∏ e ∈ b.left, table e (z.1 e) (t e))
  else 0

structure Trellis (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  starts : Fin n
  ends : Fin n
  different : starts ≠ ends
  topological : ∀ e, tail e < head e

def Trellis.pathFrom {n m : ℕ} (g : Trellis n m) :
    Fin n → List (Fin m) → Prop
  | v, [] => v = g.ends
  | v, e :: rest => g.tail e = v ∧ g.pathFrom (g.head e) rest

def pathVector {m : ℕ} (edges : List (Fin m)) (e : Fin m) : ℚ :=
  if e ∈ edges then 1 else 0

def unitFlow {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) : Prop :=
  (∀ e, 0 ≤ f e) ∧ ∀ v,
    (∑ e : Fin m, if g.tail e = v then f e else 0) -
      (∑ e : Fin m, if g.head e = v then f e else 0) =
      if v = g.starts then 1 else if v = g.ends then -1 else 0

def flowCost {m : ℕ} (cost f : Fin m → ℚ) : ℚ := ∑ e, cost e * f e

end IndelLikelihoodFlow
