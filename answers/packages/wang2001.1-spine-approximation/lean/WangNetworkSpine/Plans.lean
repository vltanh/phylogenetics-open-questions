module

public import WangNetworkSpine.Defs

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

def peak (S : Finset (Sites m)) :=
  S.filter fun P => P ≠ ∅ ∧ ∀ Q ∈ S, P ⊆ Q → P = Q

def residue (S : Finset (Sites m)) := S \ peak S

def stepCost (S : Finset (Sites m)) :=
  (peak S).card + (peak (residue S)).card + (peak (residue (residue S))).card

def privateSite (S : Finset (Sites m)) (P : Sites m) (x : Fin m) :=
  P ∈ S ∧ x ∈ P ∧ ∀ Q ∈ S, x ∈ Q → Q = P

def trim (S : Finset (Sites m)) (P : Sites m) (x : Fin m) :=
  insert (P.erase x) (S.erase P)

def shared (S : Finset (Sites m)) :=
  ∀ P ∈ S, ∀ x ∈ P, ∃ Q ∈ S, Q ≠ P ∧ x ∈ Q

inductive Schedule {m : ℕ} : Finset (Sites m) → ℕ → ℕ → Prop
  | stop : Schedule {∅} 0 0
  | cut {S : Finset (Sites m)} {P : Sites m} {x : Fin m} {r k : ℕ}
      (e : privateSite S P x) (t : Schedule (trim S P x) r k) : Schedule S r k
  | pay {S : Finset (Sites m)} {r k : ℕ}
      (e : shared S) (p : (peak S).Nonempty)
      (t : Schedule (residue (residue S)) r k) : Schedule S (r+1) (k + stepCost S)

end
end WangNetworkSpineChallenge
