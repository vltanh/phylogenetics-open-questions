module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CommonOutgroup

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Taxon (V : Type*) := Option V
abbrev Hierarchy (V : Type*) := Finset (Finset (Taxon V))
abbrev Triple (V : Type*) := Taxon V × Taxon V × Taxon V

def IsTree (H : Hierarchy V) : Prop :=
  (univ : Finset (Taxon V)) ∈ H ∧
  (∀ C ∈ H, 2 ≤ C.card) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def Displays (H : Hierarchy V) (x y z : Taxon V) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def OrientedDisplay (H : Hierarchy V) (t : Triple V) : Prop :=
  t.1 ≠ t.2.1 ∧ Displays H t.1 t.2.1 t.2.2

abbrev Displayed (H : Hierarchy V) := {t : Triple V // OrientedDisplay H t}
abbrev DistinctPairs (V : Type*) := {p : V × V // p.1 ≠ p.2}

noncomputable def orientedScore (H : Hierarchy V) : ℕ := by
  classical
  exact Fintype.card (Displayed H)

noncomputable def score (H : Hierarchy V) : ℕ := orientedScore H / 2

noncomputable def sortedScore [LinearOrder V] (H : Hierarchy V) : ℕ := by
  classical
  exact Fintype.card {t : Displayed H // t.1.1 < t.1.2.1}

def Fits (G : SimpleGraph V) (H : Hierarchy V) : Prop :=
  ∀ x y, G.Adj x y → Displays H (some x) (some y) none

def Covered (G : SimpleGraph V) : Prop := ∀ x, ∃ y, G.Adj x y

def InputDisplay (G : SimpleGraph V) (t : Triple V) : Prop :=
  ∃ x y, G.Adj x y ∧ t = (some x, some y, none)

noncomputable def orientedInputSize (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {p : V × V // G.Adj p.1 p.2}

noncomputable def inputSize (G : SimpleGraph V) : ℕ := orientedInputSize G / 2

noncomputable def sortedInputSize [LinearOrder V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {p : {q : V × V // G.Adj q.1 q.2} // p.1.1 < p.1.2}

noncomputable def extraScore (G : SimpleGraph V) (H : Hierarchy V) : ℕ :=
  score H - inputSize G

def ingroup : Finset (Taxon V) := univ.image some

def canonical : Hierarchy V := {univ, ingroup}

noncomputable def encodePair (H : Hierarchy V) (p : V → V)
    (xy : DistinctPairs V) : Triple V := by
  classical
  exact if Displays H (some xy.1.1) (some xy.1.2) none then
    (some xy.1.1, some xy.1.2, none)
  else (some xy.1.1, some (p xy.1.1), some xy.1.2)

abbrev Reach (G : SimpleGraph V) : V → V → Prop := Relation.ReflTransGen G.Adj

noncomputable def component (G : SimpleGraph V) (v : V) : Finset (Taxon V) := by
  classical
  exact (univ.filter (Reach G v)).image some

noncomputable def buildHierarchy (G : SimpleGraph V) : Hierarchy V :=
  insert univ (univ.image (component G))

abbrev TwoBlocks (s : ℕ) := Bool × Fin s

variable {s : ℕ}

def side (b : Bool) : Finset (Taxon (TwoBlocks s)) :=
  univ.filter (fun x => ∃ i, x = some (b, i))

def separated (s : ℕ) : Hierarchy (TwoBlocks s) :=
  {univ, side false, side true}

def denseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def sparseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2.val = 0 ∨ y.2.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

def denseTotal (s : ℕ) : ℕ := s * (s - 1) * (s + 1)
def optimumTotal (s : ℕ) : ℕ := s * (2 * s - 1)
def denseInput (s : ℕ) : ℕ := s * (s - 1)
def sparseInput (s : ℕ) : ℕ := 2 * (s - 1)

end CommonOutgroup
