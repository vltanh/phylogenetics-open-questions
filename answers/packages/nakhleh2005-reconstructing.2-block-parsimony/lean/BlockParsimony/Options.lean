module

public import BlockParsimony.Structure

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A V R : Type}

def admissible (S : Finset V) (L : V → A → Prop) (x : V → A) :=
  ∀ v ∈ S, L v (x v)

def batchWitness (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (L : R → V → A → Prop) (s : R → Switch V) (X : R → V → A) :=
  ∀ i, admissible S (L i) (X i) ∧
    ∀ t z, admissible S (L i) z →
      energy g (d i) S (s i) (X i) ≤ energy g (d i) S t z

def offer (g : Net V) (d : R → A → A → ℕ) (X : R → V → A)
    (v : V) (i : R) (b : Bool) := arc g (d i) (fun _ => b) (X i) v

def merge [Fintype R] (g : Net V) (d : R → A → A → ℕ)
    (X : R → V → A) : Switch V := fun v =>
  decide ((∑ i, offer g d X v i true) < ∑ i, offer g d X v i false)

def regret (cost : Bool → ℕ) (b : Bool) := cost b - mn cost

def tension [Fintype R] (g : Net V) (d : R → A → A → ℕ) (X : R → V → A)
    (v : V) := mn fun b => ∑ i, regret (offer g d X v i) b

def discord [Fintype R] (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (X : R → V → A) := ∑ v ∈ S, tension g d X v

def privateCost [Fintype R] (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (s : R → Switch V) (X : R → V → A) :=
  ∑ i, energy g (d i) S (s i) (X i)

def commonCost [Fintype R] (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (t : Switch V) (X : R → V → A) := privateCost g S d (fun _ => t) X

def force (g : Net V) (v : V) (b : Bool) : Net V :=
  ⟨g.sink,fun u i => if u = v then g.parent v b else g.parent u i⟩

def retics (g : Net V) (vs : List V) :=
  (vs.toFinset.filter g.retic).card

end
end BlockParsimony
