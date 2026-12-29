module

public import Mathlib

@[expose] public section

/-! Theorem-free definitions. The independent Palomar interface copies this file.
The rooted tree representation is its family of nonempty descendant clusters;
singletons are implicit. A sorted edge rank records every unordered pair once.
-/

namespace FastTree

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Edge (V : Type*) [LinearOrder V] := {p : V × V // p.1 < p.2}
abbrev Ranking (V : Type*) [Fintype V] [LinearOrder V] :=
  Edge V ≃ Fin (Fintype.card (Edge V))

def pair (x y : V) (h : x ≠ y) : Edge V :=
  if hxy : x < y then ⟨(x, y), hxy⟩ else ⟨(y, x), lt_of_le_of_ne (le_of_not_gt hxy) h.symm⟩

def time (r : Ranking V) (x y : V) : ℕ :=
  if h : x = y then Fintype.card (Edge V) else (r (pair x y h)).val

def Sorted (W : V → V → ℤ) (r : Ranking V) : Prop :=
  ∀ x y u v, x ≠ y → u ≠ v → W u v < W x y → time r x y < time r u v

def Step (r : Ranking V) (t : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ time r x y < t

abbrev Reach (r : Ranking V) (t : ℕ) := Relation.ReflTransGen (Step r t)

noncomputable def component (r : Ranking V) (t : ℕ) (x : V) : Finset V := by
  classical
  exact univ.filter (Reach r t x)

abbrev Hierarchy (V : Type*) := Set (Finset V)

def IsTree (H : Hierarchy V) : Prop :=
  univ ∈ H ∧ (∀ C ∈ H, C.Nonempty) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def Displays (H : Hierarchy V) (x y z : V) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def output (r : Ranking V) : Hierarchy V :=
  {C | ∃ t : Fin (Fintype.card (Edge V) + 1), ∃ x, C = component r t.val x}

noncomputable def levels (L : V → ℕ) : Hierarchy V := by
  classical
  exact {C | ∃ t, C = univ.filter (fun x => L x ≤ t) ∧ C.Nonempty}

noncomputable def positive (R : V → V → V → Prop) (x y : V) : ℤ := by
  classical
  exact ∑ z, if R x y z then 1 else 0

noncomputable def closeness (R : V → V → V → Prop) (x y : V) : ℤ :=
  positive R x y - positive (fun a b c => R a c b) x y -
  positive (fun a b c => R b c a) x y

abbrev Taxon (n : ℕ) := Option (Fin n ⊕ Fin (2*n))

noncomputable instance taxonOrder (n : ℕ) : LinearOrder (Taxon n) :=
  LinearOrder.lift' (Fintype.equivFin (Taxon n)) (Fintype.equivFin (Taxon n)).injective

def anchor (n : ℕ) : Taxon n := none
def main {n : ℕ} (i : Fin n) : Taxon n := some (.inl i)
def witness {n : ℕ} (j : Fin (2*n)) : Taxon n := some (.inr j)

def input (n : ℕ) : Taxon n → Taxon n → Taxon n → Prop
  | some (.inl i), some (.inl j), some (.inl k) => k < i ∧ k < j ∧ i ≠ j
  | none, some (.inl i), some (.inr j) => j.val < 2*n-i.val
  | some (.inl i), none, some (.inr j) => j.val < 2*n-i.val
  | _, _, _ => False

def goodLevel {n : ℕ} : Taxon n → ℕ
  | none => n
  | some (.inl i) => n-1-i.val
  | some (.inr j) => n+1+j.val

noncomputable def goodTree (n : ℕ) : Hierarchy (Taxon n) := levels goodLevel

noncomputable def bulkScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ := by
  classical
  exact ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
    if k < i ∧ i < j ∧ Displays H (main i) (main j) (main k) then 1 else 0

noncomputable def boosterScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin (2*n),
    if j.val < 2*n-i.val ∧ Displays H (anchor n) (main i) (witness j) then 1 else 0

noncomputable def familyScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ :=
  bulkScore H + boosterScore H

def bulkCount (n : ℕ) : ℕ := n.choose 3
def boosterCount (n : ℕ) : ℕ := ∑ i ∈ range n, (2 * n - i)
def inputCount (n : ℕ) : ℕ := bulkCount n + boosterCount n

def Reflective (H : Hierarchy V) : Prop :=
  IsTree H ∧ ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    Displays H x y z ∨ Displays H x z y ∨ Displays H y z x

def reflected (H : Hierarchy V) (x y z : V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Displays H x y z

abbrev Orbit (m n : ℕ) := Fin m ⊕ Fin n

noncomputable instance orbitOrder (m n : ℕ) : LinearOrder (Orbit m n) :=
  LinearOrder.lift' (Fintype.equivFin (Orbit m n)) (Fintype.equivFin (Orbit m n)).injective

def orbitInput (m n : ℕ) [NeZero m] : Orbit m n → Orbit m n → Orbit m n → Prop
  | .inl i, .inr _, .inl j => i + 2 = j
  | .inr _, .inl i, .inl j => i + 2 = j
  | _, _, _ => False

noncomputable def orbitScore {m n : ℕ} [NeZero m] (H : Hierarchy (Orbit m n)) : ℕ := by
  classical
  exact ∑ d : Fin n, ∑ i : Fin m,
    if Displays H (.inr d) (.inl i) (.inl (i+2)) then 1 else 0

def orbitLevel {m n : ℕ} (v : Orbit m n) : ℕ :=
  match v with
  | .inr d => d.val
  | .inl i => n + (if i.val % 2 = 0 then i.val else m + i.val)

/-- On abc the coefficients count ab|c, ac|b and bc|a, respectively. -/
noncomputable def row {V : Type*} (H : Hierarchy V) (a b c : V) (u v w : ℤ) : ℤ := by
  classical
  exact (if Displays H a b c then u else 0) + (if Displays H a c b then v else 0) +
    (if Displays H b c a then w else 0)

end FastTree
