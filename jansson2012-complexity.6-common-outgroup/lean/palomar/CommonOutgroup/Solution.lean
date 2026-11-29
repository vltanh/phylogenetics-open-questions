import CommonOutgroup.Main

/-!
Theorem-free definitions shared verbatim with the independent Palomar problem.
Internal descendant clusters encode rooted phylogenetic trees; leaf singletons
are implicit. `none` is the common outgroup, and `some v` is an ingroup leaf.
-/

namespace CommonOutgroupChallenge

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

/-- Each unordered rooted triplet has its two possible pair orientations. -/
noncomputable def score (H : Hierarchy V) : ℕ := orientedScore H / 2

/-- Canonical representatives for unordered rooted triplets under any leaf order. -/
noncomputable def sortedScore [LinearOrder V] (H : Hierarchy V) : ℕ := by
  classical
  exact Fintype.card {t : Displayed H // t.1.1 < t.1.2.1}

/-- A common-outgroup input is an undirected, loop-free pair graph. -/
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

/-- The fallback map used for the arbitrary-tree lower bound. -/
noncomputable def encodePair (H : Hierarchy V) (p : V → V)
    (xy : DistinctPairs V) : Triple V := by
  classical
  exact if Displays H (some xy.1.1) (some xy.1.2) none then
    (some xy.1.1, some xy.1.2, none)
  else (some xy.1.1, some (p xy.1.1), some xy.1.2)

/-- The standard finite-path relation for the input-pair graph. -/
abbrev Reach (G : SimpleGraph V) : V → V → Prop := Relation.ReflTransGen G.Adj

noncomputable def component (G : SimpleGraph V) (v : V) : Finset (Taxon V) := by
  classical
  exact (univ.filter (Reach G v)).image some

/-- BUILD's closed form for common-outgroup inputs: its recursive subinstances
contain no triplets, because none of the ingroup components contains `none`. -/
noncomputable def buildHierarchy (G : SimpleGraph V) : Hierarchy V :=
  insert univ (univ.image (component G))

abbrev TwoBlocks (s : ℕ) := Bool × Fin s

variable {s : ℕ}

def side (b : Bool) : Finset (Taxon (TwoBlocks s)) :=
  univ.filter (fun x => ∃ i, x = some (b, i))

def separated (s : ℕ) : Hierarchy (TwoBlocks s) :=
  {univ, side false, side true}

/-- Dense example: the disjoint union of two complete graphs. -/
def denseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Sparse example: two stars, each centred at its index-zero leaf. -/
def sparseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2.val = 0 ∨ y.2.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

def denseTotal (s : ℕ) : ℕ := s * (s - 1) * (s + 1)
def optimumTotal (s : ℕ) : ℕ := s * (2 * s - 1)
def denseInput (s : ℕ) : ℕ := s * (s - 1)
def sparseInput (s : ℕ) : ℕ := 2 * (s - 1)

end CommonOutgroupChallenge


namespace CommonOutgroupChallenge

/-- Section 2 / formal scope: unordered displayed-triplet count. -/
theorem score_eq_sorted {V : Type*} [Fintype V] [LinearOrder V] (H : Hierarchy V) : score H = sortedScore H := by
  exact CommonOutgroup.score_eq_sorted H

/-- Section 2: unordered input-triplet count. -/
theorem input_size_eq_sorted {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) : inputSize G = sortedInputSize G := by
  exact CommonOutgroup.input_size_eq_sorted G

/-- Theorem 1 proof: fallback display from a witness cluster. -/
theorem fallback_display {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V} {x p y : V}
    (hxp : Displays H (some x) (some p) none)
    (hxy : ¬ Displays H (some x) (some y) none) :
    Displays H (some x) (some p) (some y) := by
  exact CommonOutgroup.fallback_display hxp hxy

/-- Theorem 1 proof: injectivity of the actual triple map. -/
theorem encodePair_injective {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (p : V → V) :
    Function.Injective (encodePair H p) := by
  exact CommonOutgroup.encodePair_injective H p

/-- Theorem 1: lower bound for every feasible cluster family. -/
theorem common_outgroup_oriented_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    Fintype.card V * (Fintype.card V - 1) ≤ orientedScore H := by
  exact CommonOutgroup.common_outgroup_oriented_lower_bound G hG H hH

/-- Theorem 1: explicit feasible optimum over all output trees. -/
theorem common_outgroup_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (hV : 2 ≤ Fintype.card V) :
    IsTree (canonical (V := V)) ∧ Fits G (canonical (V := V)) ∧
    score (canonical (V := V)) = (Fintype.card V).choose 2 ∧
    ∀ H : Hierarchy V, Fits G H → score (canonical (V := V)) ≤ score H := by
  exact CommonOutgroup.common_outgroup_optimum G hG hV

/-- Theorem 1: exact additional-triplet objective. -/
theorem common_outgroup_extra_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (H : Hierarchy V) (hH : Fits G H) :
    extraScore G (canonical (V := V)) = (Fintype.card V).choose 2 - inputSize G ∧
    extraScore G (canonical (V := V)) ≤ extraScore G H := by
  exact CommonOutgroup.common_outgroup_extra_optimum G hG H hH

/-- Theorem 2: all taxa occur, so the input is nonvacuous. -/
theorem dense_covered {s : ℕ} (hs : 2 ≤ s) : Covered (denseGraph s) := by
  exact CommonOutgroup.dense_covered hs

/-- Theorem 2: all taxa occur, so the input is nonvacuous. -/
theorem sparse_covered {s : ℕ} (hs : 2 ≤ s) : Covered (sparseGraph s) := by
  exact CommonOutgroup.sparse_covered hs

/-- Theorem 2: actual pair-graph components give BUILD output. -/
theorem dense_build {s : ℕ} (hs : 2 ≤ s) : buildHierarchy (denseGraph s) = separated s := by
  exact CommonOutgroup.dense_build hs

/-- Theorem 2: actual pair-graph components give BUILD output. -/
theorem sparse_build {s : ℕ} (hs : 2 ≤ s) : buildHierarchy (sparseGraph s) = separated s := by
  exact CommonOutgroup.sparse_build hs

/-- Theorem 2: feasible BUILD tree and literal displayed-triplet score. -/
theorem dense_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (denseGraph s)) ∧
    Fits (denseGraph s) (buildHierarchy (denseGraph s)) ∧
    score (buildHierarchy (denseGraph s)) = denseTotal s := by
  exact CommonOutgroup.dense_build_score hs

/-- Theorem 2: feasible BUILD tree and literal displayed-triplet score. -/
theorem sparse_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (sparseGraph s)) ∧
    Fits (sparseGraph s) (buildHierarchy (sparseGraph s)) ∧
    score (buildHierarchy (sparseGraph s)) = denseTotal s := by
  exact CommonOutgroup.sparse_build_score hs

/-- Theorem 2: dense source-input cardinality. -/
theorem dense_input_size {s : ℕ} : inputSize (denseGraph s) = denseInput s := by
  exact CommonOutgroup.dense_input_size (s := s)

/-- Theorem 2: linear source-input cardinality. -/
theorem sparse_input_size {s : ℕ} (hs : 2 ≤ s) : inputSize (sparseGraph s) = sparseInput s := by
  exact CommonOutgroup.sparse_input_size hs

/-- Theorem 2: exact optimal and BUILD additional-triplet counts. -/
theorem dense_extra_scores {s : ℕ} (hs : 2 ≤ s) :
    extraScore (denseGraph s) (canonical (V := TwoBlocks s)) = s * s ∧
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) = s * s * (s - 1) := by
  exact CommonOutgroup.dense_extra_scores hs

/-- Theorem 2, equation (1): exact total-triplet ratio. -/
theorem total_ratio_identity {s : ℕ} (hs : 2 ≤ s) :
    (denseTotal s : ℚ) / optimumTotal s =
      ((2 * s + 1 : ℕ) : ℚ) / 4 - 3 / (4 * ((2 * s - 1 : ℕ) : ℚ)) := by
  exact CommonOutgroup.total_ratio_identity hs

/-- Theorem 2: integer witnesses for unbounded extra-triplet loss. -/
theorem dense_extra_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧
      0 < extraScore (denseGraph s) (canonical (V := TwoBlocks s)) ∧
      k * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) <
        extraScore (denseGraph s) (buildHierarchy (denseGraph s)) := by
  exact CommonOutgroup.dense_extra_unbounded k

/-- Corollary 3: exact intersection of the two input-tree triplet sets. -/
theorem dense_consensus_input {s : ℕ} (t : Triple (TwoBlocks s)) :
    (OrientedDisplay (canonical (V := TwoBlocks s)) t ∧
      OrientedDisplay (separated s) t) ↔ InputDisplay (denseGraph s) t := by
  exact CommonOutgroup.dense_consensus_input t

/-- Corollary 3: equality of supertree and local-consensus feasible sets. -/
theorem dense_consensus_feasible {s : ℕ} (H : Hierarchy (TwoBlocks s)) :
    (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
      OrientedDisplay (separated s) t → OrientedDisplay H t) ↔
      Fits (denseGraph s) H := by
  exact CommonOutgroup.dense_consensus_feasible H

/-- Corollary 3: two valid nonbinary input trees and optimal local consensus. -/
theorem two_tree_consensus_optimum {s : ℕ} (hs : 2 ≤ s) :
    IsTree (canonical (V := TwoBlocks s)) ∧ IsTree (separated s) ∧
    ∀ H : Hierarchy (TwoBlocks s),
      (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
        OrientedDisplay (separated s) t → OrientedDisplay H t) →
      score (canonical (V := TwoBlocks s)) ≤ score H := by
  exact CommonOutgroup.two_tree_consensus_optimum hs

/-- Theorem 2: integer witnesses with linearly many input triplets. -/
theorem sparse_total_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ inputSize (sparseGraph s) = 2 * (s - 1) ∧
      k * score (canonical (V := TwoBlocks s)) <
        score (buildHierarchy (sparseGraph s)) := by
  exact CommonOutgroup.sparse_total_unbounded k

end CommonOutgroupChallenge
