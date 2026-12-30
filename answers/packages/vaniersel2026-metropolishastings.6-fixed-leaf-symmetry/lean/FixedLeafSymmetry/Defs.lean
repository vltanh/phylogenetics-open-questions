module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry

variable {V : Type*}

def treeCount (n r : ℕ) := n + r - 1

def arcCount (n r : ℕ) := 2 * n + 3 * r - 1

noncomputable def weightSum [Fintype V] (autOrder : V → ℕ) : ℚ :=
  ∑ v, (1 : ℚ) / (autOrder v : ℚ)

noncomputable def markedWeightSum [Fintype V] (autOrder marks : V → ℕ) : ℚ :=
  ∑ v, (marks v : ℚ) / (autOrder v : ℚ)

noncomputable def arcMultiplicities (m c : ℕ) : Finset (Fin m → Fin (c + 1)) := by
  classical
  exact Finset.univ.filter fun h => (∑ i, (h i).val) = c

open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

inductive Kind (n : ℕ)
  | root
  | leaf (i : Fin n)
  | tree
  | ret
  deriving DecidableEq, Fintype

def Kind.inn : Kind n → ℕ
  | .root => 0
  | .ret => 2
  | _ => 1

def Kind.out : Kind n → ℕ
  | .leaf _ => 0
  | .tree => 2
  | _ => 1

/-- Binary networks allowing parallel arcs. The multiplicity matrix counts directed arcs.
The stem and fixed labels each have a unique vertex. -/
structure Net (n : ℕ) where
  V : Type
  [fin : Fintype V]
  K : V → Kind n
  w : V → V → ℕ
  row (x : V) : ∑ y, w x y = (K x).out
  col (x : V) : ∑ y, w y x = (K x).inn
  stem : ∃! x, K x = .root
  leaves (i : Fin n) : ∃! x, K x = .leaf i
  acyclic : ∃ h : V → ℕ, ∀ x y, 0 < w x y → h x < h y

attribute [instance] Net.fin

namespace Net

variable (G : Net n)

def rank : ℕ := #{x | G.K x = .ret}
def arcs : ℕ := ∑ x, ∑ y, G.w x y

def Simple : Prop := ∀ x y, G.w x y ≤ 1

@[ext]
structure Iso {n : ℕ} (G H : Net n) where
  f : G.V ≃ H.V
  kind (x : G.V) : H.K (f x) = G.K x
  arc (x y : G.V) : H.w (f x) (f y) = G.w x y

variable {G} {H J : Net n}

def Iso.refl (G : Net n) : G.Iso G := ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

def Iso.symm (e : G.Iso H) : H.Iso G where
  f := e.f.symm
  kind x := by simpa using (e.kind (e.f.symm x)).symm
  arc x y := by simpa using (e.arc (e.f.symm x) (e.f.symm y)).symm

def Iso.trans (e : G.Iso H) (d : H.Iso J) : G.Iso J where
  f := e.f.trans d.f
  kind x := (d.kind (e.f x)).trans (e.kind x)
  arc x y := (d.arc (e.f x) (e.f y)).trans (e.arc x y)

def Symmetric (G : Net n) : Prop := ∃ e : G.Iso G, ∃ x, e.f x ≠ x
def order (G : Net n) := Nat.card (G.Iso G)

def mass (G : Net n) : ℝ := if G.Simple then 1 / G.order else 0

end Net

variable {r : ℕ}

def sameNet (n r : ℕ) : Setoid {G : Net n // G.rank = r} where
  r A B := Nonempty (A.val.Iso B.val)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

/-- Isomorphism classes at a fixed leaf count and rank. -/
def Tier (n r : ℕ) := Quotient (sameNet n r)

namespace Tier

def rep (x : Tier n r) := (Quotient.out (s := sameNet n r) x).val

end Tier

/-- The auxiliary model allows parallel arcs. Symmetry acts on vertices. -/
def total (n r : ℕ) := Nat.card (Tier n r)

def moved (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Symmetric}

/-- Counts in the simple model of van Iersel et al., Definition 7. -/
def simple (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple}

def symmetric (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple ∧ x.rep.Symmetric}

def rigid (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple ∧ ¬x.rep.Symmetric}

def weight (n r : ℕ) : ℝ := ∑ᶠ x : Tier n r, x.rep.mass

/-- Uniform symmetry probability. The denominator is positive at rank at least two. -/
def probability (n r : ℕ) : ℝ := (symmetric n r : ℝ) / simple n r

/-- Total variation, summed over the excess of reciprocal mass over uniform mass. -/
def bias (n r : ℕ) : ℝ :=
  ∑ᶠ x : Tier n r, max (x.rep.mass / weight n r -
    (if x.rep.Simple then (1:ℝ) / simple n r else 0)) 0

end
end FixedLeafSymmetry
