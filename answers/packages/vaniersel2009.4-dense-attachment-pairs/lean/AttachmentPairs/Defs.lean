module
public import Mathlib
@[expose] public section

namespace AttachmentPairs

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)

structure Network where
  vertices : Taxa
  arcs : Arcs
  root : Nat
  leaf : Nat → Nat

def parents (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.2 = v)).image Prod.fst

def Network.switch (N : Network) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (parents F v).card = 1

def reachable (F : Arcs) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ F)

def runs (prev : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b && !prev then 1 else 0) + runs b bs

def displayAt (N : Network) (f : Fin 3 → Nat) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices,
    reachable F v (f 0) ∧ reachable F v (f 1) ∧ ¬ reachable F v (f 2)

def linkProbes (N : Network) (p q h x : Nat) : Network :=
  ⟨insert h (insert x N.vertices), N.arcs ∪ {(p,h),(q,h),(h,x)}, N.root,N.leaf⟩

open scoped BigOperators

def impulse (boundary position : Nat) : ℤ := if position = boundary then 1 else 0

def intervalIndicator (lo hi position : Nat) : ℤ :=
  if lo ≤ position ∧ position < hi then 1 else 0

def corners (lo₁ hi₁ lo₂ hi₂ : Nat) (weight : ℤ) (r c : Nat) : ℤ :=
  weight * (impulse lo₁ r - impulse hi₁ r) * (impulse lo₂ c - impulse hi₂ c)

def prefixSum (table : Nat → Nat → ℤ) (i j : Nat) : ℤ :=
  ∑ r ∈ Finset.range (i + 1), ∑ c ∈ Finset.range (j + 1), table r c

structure Rectangle where
  firstLo : Nat
  firstHi : Nat
  secondLo : Nat
  secondHi : Nat
  weight : ℤ

def Rectangle.corners (r : Rectangle) : Nat → Nat → ℤ :=
  AttachmentPairs.corners r.firstLo r.firstHi r.secondLo r.secondHi r.weight

def Rectangle.atPair (r : Rectangle) (i j : Nat) : ℤ :=
  r.weight * intervalIndicator r.firstLo r.firstHi i *
    intervalIndicator r.secondLo r.secondHi j

end AttachmentPairs
