module

public import MuFingerprint.Defs

@[expose] public section

namespace MuFingerprint

/-- The labels in each part have integer positions. -/
structure Layout (X G : Type*) where
  group : X → G
  pos : X → ℤ

/-- On each part the vector is constant plus the indicator of one interval. -/
def Profiled {X G : Type*} (L : Layout X G) (v : Vector X) : Prop :=
  ∀ g, ∃ m a b : ℤ, ∀ x, L.group x = g →
    (v x : ℤ) = m + if a ≤ L.pos x ∧ L.pos x ≤ b then 1 else 0

def energy {X : Type*} [Fintype X] (v : Vector X) : ℤ :=
  ∑ x, (v x : ℤ)^2

def moment {X G : Type*} [Fintype X] [DecidableEq G] (L : Layout X G)
    (v : Vector X) (g : G) (k : Fin 3) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => L.group x = g), (v x : ℤ) * (L.pos x)^k.val

def sweep {X G : Type*} [DecidableEq G] (L : Layout X G) {n : ℕ} (N : Network X n)
    (i : Fin n) (g : G) (k : Fin 3) : ℤ :=
  eval N (fun x => if L.group x = g then (L.pos x)^k.val else 0) i

def signatures {X G H : Type*} [DecidableEq G] [DecidableEq H] (L : Layout X G)
    (R : Layout X H) {n : ℕ} (N : Network X n) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => (sweep L N i, sweep R N i))

open scoped Classical in
/-- A suffix of unique incoming arcs in a component determines the leaf counts. -/
def TailChain {V : Type*} (paths : V → V → ℕ) : V → List V → V → Prop
  | r, [], y => r = y
  | r, z :: zs, y =>
    (∀ x, paths x z = paths x r + if x = z then 1 else 0) ∧ TailChain paths z zs y

end MuFingerprint
