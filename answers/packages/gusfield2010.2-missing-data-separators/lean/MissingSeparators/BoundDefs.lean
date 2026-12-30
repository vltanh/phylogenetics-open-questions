module

public import MissingSeparators.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical

variable {V A C B : Type}

def FullAt (R : V → V → Prop) (S : Set V) (s : V) :=
  ∀ v ∈ S, ∃ u, Avoid R S s u ∧ R u v

def Has (M : A → C → Option B) (r : A) (v : C × B) : Prop := M r v.1 = some v.2

def Cooccurs (M : A → C → Option B) (x y : C × B) : Prop :=
  x.1 ≠ y.1 ∧ ∃ r, Has M r x ∧ Has M r y

def Split (M : A → C → Option B) (P : A → Prop) (v : C × B) :=
  (∃ r, Has M r v ∧ P r) ∧ ∃ r, Has M r v ∧ ¬P r

def touches (M : A → C → Option B) (S : Set (C × B)) (s : C × B) (r : A) :=
  ∃ v, Has M r v ∧ Avoid (Cooccurs M) S s v

abbrev Observed (M : A → C → Option B) (c : C) := {b : B // ∃ r, M r c = some b}
abbrev Missing (M : A → C → Option B) (c : C) := {r : A // M r c = none}
abbrev Block (M : A → C → Option B) (c : C) := Observed M c ⊕ Missing M c

def blockAt (M : A → C → Option B) (c : C) (r : A) : Block M c :=
  match h : M r c with
  | some b => .inl ⟨b,r,h⟩
  | none => .inr ⟨r,h⟩

def fullTest (M : A → C → Option B) (S : Set (C × B)) :=
  ∃ x y, (∃ r, Has M r x) ∧ (∃ r, Has M r y) ∧ x ∉ S ∧ y ∉ S ∧
    ¬Avoid (Cooccurs M) S x y ∧ FullAt (Cooccurs M) S x ∧ FullAt (Cooccurs M) S y

variable [Fintype A] [Fintype C] [Fintype B]

noncomputable def candidate (M : A → C → Option B) (c : C) (f : Block M c → Bool) :=
  univ.filter (Split M (fun r => f (blockAt M c r) = true))

noncomputable def candidates (M : A → C → Option B) (c : C) :=
  univ.image (candidate M c)

noncomputable def allCandidates (M : A → C → Option B) :=
  univ.biUnion (candidates M)

def Lawful (S : Finset (C × B)) :=
  S.card < Fintype.card C ∧ ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v

noncomputable def listed (M : A → C → Option B) :=
  (allCandidates M).filter (fun S => Lawful S ∧ fullTest M (S : Set (C × B)))

def requested (M : A → C → Option B) (S : Finset (C × B)) :=
  Lawful S ∧ ∃ x y, (∃ r, Has M r x) ∧ (∃ r, Has M r y) ∧
    MinimalSeparator (Cooccurs M) (S : Set (C × B)) x y

noncomputable def arity (M : A → C → Option B) (c : C) := Fintype.card (Observed M c)

noncomputable def holes (M : A → C → Option B) (c : C) := Fintype.card (Missing M c)

noncomputable def limited (M : A → C → Option B) (D : Finset C) :=
  (D.biUnion (candidates M)).filter (fun U =>
    U.card < D.card ∧ Lawful U ∧ fullTest M (U : Set (C × B)))

end MissingSeparators
