import CompatibleCuts.Main

/-!
Canonical, theorem-free definitions. A rooted phylogenetic tree is represented by
its internal descendant clusters. Singletons (the leaves) are implicit. Laminarity,
the full root cluster, and cardinality at least two are precisely the usual finite
hierarchy representation; in particular, unary internal vertices are excluded.
-/

namespace CompatibleCutsChallenge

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

end CompatibleCutsChallenge

namespace CompatibleCutsChallenge

theorem inputTriplets_card {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) :
    (inputTriplets E).card = 2 * E.card := by
  exact CompatibleCuts.inputTriplets_card E hE

theorem inputScore_eq_score {V : Type*} [Fintype V] [LinearOrder V] (H : Hierarchy V) (E : Finset (V × V))
    (hE : SimpleEdges E) : inputScore H E = score H E := by
  exact CompatibleCuts.inputScore_eq_score H E hE

theorem compatible_input {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E)
    (hn : 2 ≤ Fintype.card V) :
    IsTree (starTree (id : V → V)) ∧
    (starTree (id : V → V)).card = Fintype.card V + 1 ∧
    ∀ e ∈ inputTriplets E, PrivateDisplay (starTree (id : V → V)) e.1 e.2 := by
  exact CompatibleCuts.compatible_input E hE hn

theorem occurrences_exact {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) (v : V) :
    occurrence E v false = 2 * degree E v ∧ occurrence E v true = degree E v := by
  exact CompatibleCuts.occurrences_exact E hE v

theorem bounded_occurrences {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E)
    (hdeg : ∀ v, degree E v ≤ 3) (v : V) :
    occurrence E v false ≤ 6 ∧ occurrence E v true ≤ 3 := by
  exact CompatibleCuts.bounded_occurrences E hE hdeg v

theorem exists_surjective_refinement {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (c : V → C)
    (hcard : Fintype.card C ≤ Fintype.card V) :
    ∃ d : V → C, Function.Surjective d ∧ RefinesColoring c d := by
  exact CompatibleCuts.exists_surjective_refinement c hcard

theorem two_node_extract {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) (hcard : H.card = 2)
    (E : Finset (V × V)) :
    ∃ c : V → Fin 2, score H E ≤ cutScore E c := by
  exact CompatibleCuts.two_node_extract H hH hcard E

theorem two_node_construct {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (c : V → Fin 2)
    (hn : 2 ≤ Fintype.card V) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = 2 ∧ cutScore E c ≤ score H E := by
  exact CompatibleCuts.two_node_construct E c hn

theorem many_node_extract {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) {k : ℕ}
    (hk : 2 ≤ k) (hcard : H.card = k + 1) (E : Finset (V × V)) :
    ∃ c : V → Fin k, score H E ≤ 2 * cutScore E c := by
  exact CompatibleCuts.many_node_extract H hH hk hcard E

theorem many_node_construct {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (c : V → Fin k) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = k + 1 ∧
      2 * cutScore E c ≤ score H E := by
  exact CompatibleCuts.many_node_construct E hk hn c

theorem two_node_threshold {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E 2 b ↔ CutThreshold E 2 b := by
  exact CompatibleCuts.two_node_threshold E hn b

theorem many_node_threshold {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E (k + 1) (2 * b) ↔ CutThreshold E k b := by
  exact CompatibleCuts.many_node_threshold E hk hn b

theorem one_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) : treeOpt E 1 = 0 := by
  exact CompatibleCuts.one_node_optimum E

theorem two_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) :
    treeOpt E 2 = cutOpt E 2 := by
  exact CompatibleCuts.two_node_optimum E hn

theorem many_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) : treeOpt E (k + 1) = 2 * cutOpt E k := by
  exact CompatibleCuts.many_node_optimum E hk hn

end CompatibleCutsChallenge
