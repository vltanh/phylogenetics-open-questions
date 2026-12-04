import Mathlib

open scoped BigOperators

namespace AstralQuboDraft

structure SplitRule (A : Type*) where
  parent : Finset A
  left : Finset A
  right : Finset A

def SplitRule.admissible {A : Type*} [DecidableEq A] (r : SplitRule A)
    (root : Finset A) : Prop :=
  r.left.Nonempty ∧ r.right.Nonempty ∧ Disjoint r.left r.right ∧
    r.left ∪ r.right = r.parent ∧ r.parent ⊆ root

inductive Derivation {A P : Type*} (rule : P → SplitRule A) : Finset A → Type
  | leaf (a : A) : Derivation rule {a}
  | split (p : P) :
      Derivation rule (rule p).left →
      Derivation rule (rule p).right →
      Derivation rule (rule p).parent

def Derivation.labels {A P : Type*} {rule : P → SplitRule A} {c : Finset A} :
    Derivation rule c → List P
  | .leaf _ => []
  | .split p left right => p :: left.labels ++ right.labels

def bitValue (bit : Bool) : ℚ := if bit then 1 else 0

def Derivation.vector {A P : Type*} [DecidableEq P] {rule : P → SplitRule A}
    {root : Finset A} (tree : Derivation rule root) : P → Bool :=
  fun p => decide (p ∈ tree.labels)

noncomputable def residual {A P : Type*} [DecidableEq A] [Fintype P]
    (rule : P → SplitRule A) (root c : Finset A) (selection : P → ℚ) : ℚ :=
  (∑ p, if (rule p).parent = c then selection p else 0) -
  (∑ p, if (rule p).left = c ∨ (rule p).right = c then selection p else 0) -
  (if c = root then 1 else 0)

def balanced {A P : Type*} [DecidableEq A] [Fintype P]
    (rule : P → SplitRule A) (root : Finset A) (selection : P → ℚ) : Prop :=
  ∀ c ⊆ root, 2 ≤ c.card → residual rule root c selection = 0

def quartetCap (t : ℕ) : ℚ :=
  if t ≤ 1 then 0 else if t = 2 then 1 else 2

noncomputable def score {P : Type*} [Fintype P] (weight : P → ℚ) (bits : P → Bool) : ℚ :=
  ∑ p, weight p * bitValue (bits p)

def slack {A P : Type*} (rule : P → SplitRule A) (potential : Finset A → ℚ)
    (weight : P → ℚ) (p : P) : ℚ :=
  potential (rule p).parent - potential (rule p).left -
    potential (rule p).right - weight p

noncomputable def quboEnergy {A P : Type*} [DecidableEq A] [Fintype P]
    (rule : P → SplitRule A) (root : Finset A) (potential : Finset A → ℚ)
    (weight : P → ℚ) (penalty : ℚ) (bits : P → Bool) : ℚ :=
  score (slack rule potential weight) bits +
    penalty * ∑ c ∈ root.powerset.filter (fun c => 2 ≤ c.card),
      (residual rule root c (fun p => bitValue (bits p))) ^ 2

noncomputable def hamming {P : Type*} [Fintype P] (a b : P → Bool) : ℚ :=
  ∑ p, if a p = b p then 0 else 1

end AstralQuboDraft
