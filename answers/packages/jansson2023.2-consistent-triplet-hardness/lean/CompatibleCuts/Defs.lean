import Mathlib

/-!
Canonical, theorem-free definitions. A rooted phylogenetic tree is represented by
its internal descendant clusters. Singletons (the leaves) are implicit. Laminarity,
the full root cluster, and cardinality at least two are precisely the usual finite
hierarchy representation; in particular, unary internal vertices are excluded.
-/

namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Taxon (V : Type*) := V × Bool
abbrev Hierarchy (V : Type*) := Finset (Finset (Taxon V))

def IsTree (H : Hierarchy V) : Prop :=
  (univ : Finset (Taxon V)) ∈ H ∧
  (∀ C ∈ H, 2 ≤ C.card) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def Displays (H : Hierarchy V) (x y z : Taxon V) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def PrivateDisplay (H : Hierarchy V) (u v : V) : Prop :=
  Displays H (u, false) (u, true) (v, false)

noncomputable def indicator (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

/-- One orientation of each simple undirected edge is supplied. -/
def SimpleEdges [LinearOrder V] (E : Finset (V × V)) : Prop :=
  ∀ e ∈ E, e.1 < e.2

/-- `(u,v)` encodes the actual triplet `a_u b_u | a_v`. -/
def inputTriplets (E : Finset (V × V)) : Finset (V × V) :=
  E ∪ E.image Prod.swap

noncomputable def degree (E : Finset (V × V)) (v : V) : ℕ :=
  ∑ e ∈ E, indicator (v = e.1 ∨ v = e.2)

/-- Count input triplets containing the taxon `(v,b)`, once per triplet. -/
noncomputable def occurrence (E : Finset (V × V)) (v : V) (b : Bool) : ℕ :=
  ∑ e ∈ inputTriplets E, indicator (v = e.1 ∨ (b = false ∧ v = e.2))

noncomputable def inputScore (H : Hierarchy V) (E : Finset (V × V)) : ℕ :=
  ∑ e ∈ inputTriplets E, indicator (PrivateDisplay H e.1 e.2)

/-- Edge-indexed score; `inputScore_eq_score` identifies this with the set score. -/
noncomputable def score (H : Hierarchy V) (E : Finset (V × V)) : ℕ :=
  ∑ e ∈ E, (indicator (PrivateDisplay H e.1 e.2) +
    indicator (PrivateDisplay H e.2 e.1))

noncomputable def cutScore {C : Type*} [DecidableEq C]
    (E : Finset (V × V)) (c : V → C) : ℕ :=
  ∑ e ∈ E, indicator (c e.1 ≠ c e.2)

def block {C : Type*} [DecidableEq C] (c : V → C) (i : C) : Finset (Taxon V) :=
  univ.filter (fun x => c x.1 = i)

def starTree {C : Type*} [Fintype C] [DecidableEq C] (c : V → C) : Hierarchy V :=
  insert univ (univ.image (block c))

def twoTree (c : V → Fin 2) : Hierarchy V :=
  {univ, block c 0}

def RefinesColoring {C : Type*} (c d : V → C) : Prop :=
  ∀ u v, c u ≠ c v → d u ≠ d v

noncomputable def cutOpt (E : Finset (V × V)) (k : ℕ) : ℕ := by
  classical
  exact (univ : Finset (V → Fin k)).sup (cutScore E)

noncomputable def treeOpt (E : Finset (V × V)) (q : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Hierarchy V)).filter (fun H => IsTree H ∧ H.card = q)).sup
    (fun H => score H E)

def TreeThreshold (E : Finset (V × V)) (q b : ℕ) : Prop :=
  ∃ H : Hierarchy V, IsTree H ∧ H.card = q ∧ b ≤ score H E

def CutThreshold (E : Finset (V × V)) (k b : ℕ) : Prop :=
  ∃ c : V → Fin k, b ≤ cutScore E c

end CompatibleCuts
