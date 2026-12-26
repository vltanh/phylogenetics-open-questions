module

public import OrdinalLCA.ProblemDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

def blockBound (m s : ℕ) :=
  2*m + (m/s + 1) * ((s + 2*2^s)^2 + 2*m)

namespace Routing

variable {n k : ℕ}

structure Setup (n k : ℕ) where
  E : Edges n
  block : Fin n → Fin k
  keep : Fin n → Finset (Fin n)

variable (G : Setup n k)

def lt (x a : Fin n) := Below G.E x a ∧ x ≠ a

def predecessors (i : Fin k) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun a => G.block a = i ∧ lt G x a

def hasLeast (S : Finset (Fin n)) := ∃ a ∈ S, ∀ b ∈ S, Below G.E a b

def valid (i : Fin k) (S : Finset (Fin n)) :=
  S.Nonempty ∧ ¬ hasLeast G S ∧ ∃ x, S = predecessors G i x

abbrev Hub := {p : Fin k × Finset (Fin n) × Bool // valid G p.1 p.2.1}
abbrev V := Fin n ⊕ Hub G

def block : V G → Fin k
  | .inl a => G.block a
  | .inr p => p.val.1

def owners : V G → Finset (Fin n)
  | .inl a => {a}
  | .inr p => p.val.2.1

def interiorArc (a b : V G) : Prop :=
  block G a = block G b ∧ match b with
    | .inl x => ∀ u ∈ owners G a, lt G x u
    | .inr _ => owners G a ⊂ owners G b

def gateway (x : Fin n) : V G → Prop
  | .inl a => a ∈ predecessors G (G.block a) x ∧
      ∀ b ∈ predecessors G (G.block a) x, Below G.E a b
  | .inr p => p.val.2.1 = predecessors G p.val.1 x

def link : V G → V G → Prop
  | a, .inl x => gateway G x a
  | _, .inr _ => False

def guardArc : V G → V G → Prop
  | .inl a, .inl x => x ∈ G.keep a
  | _, _ => False

def arc (a b : V G) := interiorArc G a b ∨ link G a b ∨ guardArc G a b

def sound :=
  Topological G.E ∧
    (∀ a, (G.keep a).card ≤ 2) ∧
    (∀ a x, x ∈ G.keep a → lt G x a) ∧
    (∀ a, outdegree G.E a ≠ 0 → (G.keep a).card = 2)

def visible (x : Fin n) : V G → Prop
  | .inl a => Below G.E x a
  | .inr p => ∀ b ∈ p.val.2.1, lt G x b

end Routing
end OrdinalLCA
