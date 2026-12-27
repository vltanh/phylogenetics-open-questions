module

public import TreeThresholds.SpectrumDefs
public import TreeThresholds.BinaryDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

open Nat.Partrec

namespace Fork

variable (e : ℕ)

abbrev X := Fin (e+4)
def a : X e := ⟨0,by omega⟩
def b : X e := ⟨1,by omega⟩
def c : X e := ⟨2,by omega⟩

def p : Label (X e) := ⟨{a e,b e},by rw [card_pair (by simp [a,b])];omega⟩
def q : Label (X e) := ⟨{b e,c e},by rw [card_pair (by simp [b,c])];omega⟩
def t : Label (X e) := ⟨{a e,c e},by rw [card_pair (by simp [a,c])];omega⟩

end Fork

def overlap (e : ℕ) : Input (Fin (e+4)) :=
  ⟨{(Fork.p e,Fork.t e),(Fork.q e,Fork.t e)},∅,∅⟩

def simulation (e m : ℕ) : Bool :=
  (Code.evaln m (Denumerable.ofNat Code e) 0).isSome

def delayed (n : ℕ) : Family (Fin n) := fun k G =>
  G.Rooted ∧ G.NoUnary ∧
    (G.IsTree ∨ (4 ≤ n ∧ n+3 ≤ k ∧ simulation (n-4) (k-(n+3)) = true))

def delayedQuery (e : ℕ) : Prop :=
  ∃ k G, delayed (e+4) k G ∧ G.Realizes (overlap e)

end TreeThresholdsDraft
