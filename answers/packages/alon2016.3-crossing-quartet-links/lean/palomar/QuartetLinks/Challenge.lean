module

public import Mathlib

public section

namespace QuartetLinksChallenge

/-- A path specifies both endpoints and visits each vertex at most once. -/
def IsSimplePath {V : Type} (adj : V → V → Bool) (x y : V) (p : List V) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧
    ∀ e ∈ p.zip (p.drop 1), adj e.1 e.2 = true

/-- Labelled binary unrooted trees. For one label the unique vertex has
degree zero. Allow the empty graph on zero labels for induced restrictions. -/
structure PhyloTree (X : Type) [Fintype X] where
  order : ℕ
  adj : Fin order → Fin order → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false
  paths : ∀ x y, ∃! p : List (Fin order), IsSimplePath adj x y p
  label : X → Fin order
  injective : Function.Injective label
  leaf_degree : ∀ u,
    (Finset.univ.filter (fun v => adj (label u) v = true)).card =
      if Fintype.card X = 1 then 0 else 1
  branch_degree : ∀ v, (∀ u, label u ≠ v) →
    (Finset.univ.filter (fun w => adj v w = true)).card = 3
  empty_order : Fintype.card X = 0 → order = 0

/-- The quartet ab|cd is displayed exactly when the two paths are disjoint. -/
def Quartet {X : Type} [Fintype X] (T : PhyloTree X) (a b c d : X) : Prop :=
  ∃ p q : List (Fin T.order),
    IsSimplePath T.adj (T.label a) (T.label b) p ∧
    IsSimplePath T.adj (T.label c) (T.label d) q ∧
    Disjoint (↑p.toFinset : Set (Fin T.order)) ↑q.toFinset

abbrev Hypergraph (X : Type) := Finset (Finset X)

def CrossesOn {X : Type} [Fintype X] [DecidableEq X]
    (T₁ T₂ : PhyloTree X) (S : Finset X) : Prop :=
  S.card = 4 ∧ ∃ a b c d : X,
    S = {a, b, c, d} ∧ ¬ (Quartet T₁ a b c d ↔ Quartet T₂ a b c d)

noncomputable def Disagreement {X : Type} [Fintype X] [DecidableEq X]
    (T₁ T₂ : PhyloTree X) : Hypergraph X := by
  classical
  exact (Finset.univ.powersetCard 4).filter (CrossesOn T₁ T₂)

def IsRealizable {X : Type} [Fintype X] [DecidableEq X] (H : Hypergraph X) : Prop :=
  ∃ T₁ T₂ : PhyloTree X, H = Disagreement T₁ T₂

/-- Two strict orders represented by injective rank functions. -/
def IsPermutationGraph {X : Type} (G : X → X → Prop) : Prop :=
  ∃ rank₁ rank₂ : X → ℕ,
    Function.Injective rank₁ ∧ Function.Injective rank₂ ∧
    ∀ x y, G x y ↔
      (rank₁ x < rank₁ y ∧ rank₂ y < rank₂ x) ∨
      (rank₁ y < rank₁ x ∧ rank₂ x < rank₂ y)

abbrev TwoAnchors (X : Type) := Sum Bool X

def PairLink {X : Type} [DecidableEq X] (H : Hypergraph (TwoAnchors X))
    (x y : X) : Prop :=
  x ≠ y ∧ ({.inl false, .inl true, .inr x, .inr y} : Finset (TwoAnchors X)) ∈ H

def AnchoredCaterpillar {X : Type} [Fintype X] (T : PhyloTree (TwoAnchors X)) : Prop :=
  ∃ p : List (Fin T.order),
    IsSimplePath T.adj (T.label (.inl false)) (T.label (.inl true)) p ∧
    ∀ v, (∀ x, T.label x ≠ v) → v ∈ p

/-- Theorem 1, necessity. Sort by the gate in the other tree in reverse
inside ties, using a common rank only on double ties. -/
theorem pair_link_is_permutation {X : Type} [Fintype X] [DecidableEq X]
    (T₁ T₂ : PhyloTree (TwoAnchors X)) :
    IsPermutationGraph (PairLink (Disagreement T₁ T₂)) := by
  sorry

/-- Theorem 1, sufficiency by attaching ranked leaves to the two paths. -/
theorem permutation_link_has_caterpillars {X : Type} [Fintype X] [DecidableEq X]
    (G : X → X → Prop) (h : IsPermutationGraph G) :
    ∃ T₁ T₂ : PhyloTree (TwoAnchors X),
      AnchoredCaterpillar T₁ ∧ AnchoredCaterpillar T₂ ∧
        ∀ x y, PairLink (Disagreement T₁ T₂) x y ↔ G x y := by
  sorry

def SupportedAtAnchor {X : Type} [DecidableEq X] (H : Hypergraph (Option X)) : Prop :=
  ∀ S ∈ H, S.card = 4 ∧ none ∈ S

/-- A colour gives the part of each leaf. Empty link is permitted. -/
def IsMultipartiteAtAnchor {X : Type} [DecidableEq X] (H : Hypergraph (Option X)) :
    Prop :=
  ∃ part : X → ℕ, ∀ S : Finset (Option X),
    S ∈ H ↔ ∃ x y z : X, S = {none, some x, some y, some z} ∧
      part x ≠ part y ∧ part x ≠ part z ∧ part y ≠ part z

/-- Theorem 2. The common restricted tree admits the same quartet
system in both inputs. The gates on the attachment path give the parts. -/
theorem one_anchor_iff_multipartite {X : Type} [Fintype X] [DecidableEq X]
    (H : Hypergraph (Option X)) (hX : 3 ≤ Fintype.card X)
    (hH : SupportedAtAnchor H) :
    IsRealizable H ↔ IsMultipartiteAtAnchor H := by
  sorry

noncomputable def Restriction {X : Type} [Fintype X] [DecidableEq X]
    (H : Hypergraph X) (Y : Finset X) : Hypergraph (↥Y) := by
  classical
  exact (Finset.univ.powersetCard 4).filter
    (fun S => S.image (fun x : ↥Y => x.val) ∈ H)

def IsMinimalForbidden {X : Type} [Fintype X] [DecidableEq X]
    (H : Hypergraph X) : Prop :=
  (∀ S ∈ H, S.card = 4) ∧ ¬ IsRealizable H ∧
    ∀ Y : Finset X, Y ≠ Finset.univ → IsRealizable (Restriction H Y)

def Relabel {X : Type} [DecidableEq X] (H : Hypergraph X) (e : X ≃ X) :
    Hypergraph X :=
  H.image (fun S => S.image e)

def FourSets (n : ℕ) : List (Finset (Fin n)) :=
  let labels := List.ofFn (fun i : Fin n => i)
  labels.flatMap fun a =>
    labels.flatMap fun b =>
      labels.flatMap fun c =>
        labels.filterMap fun d =>
          if a < b ∧ b < c ∧ c < d then some {a, b, c, d} else none

def EdgesOfMask (n code : ℕ) : Hypergraph (Fin n) :=
  ((((FourSets n).zipIdx 0).filter (fun e : Finset (Fin n) × Nat => decide (code / 2 ^ e.2 % 2 = 1))).map Prod.fst).toFinset

def Representatives : ℕ → List ℕ
  | 5 => [1, 7]
  | 6 => [235, 236, 3306, 3309, 3440, 3447, 32767]
  | 7 => [3454861299, 3455057919, 3455909887, 4093640703, 4293916798, 4293917167,
          4293917679, 4293918207, 4293918463, 4293918719, 4294966764, 4294967007,
          17145247551, 17145247615, 17145249791, 17145266175, 17146313727]
  | _ => []

/-- Proposition 3, checked by an independent finite Python enumeration.
The draft Lean proof will connect the mask enumeration to IsRealizable. -/
theorem small_obstruction_representatives (n : ℕ) (hn : n ≤ 7) :
    (∀ H : Hypergraph (Fin n), IsMinimalForbidden H ↔
      ∃ code ∈ Representatives n, ∃ e : Fin n ≃ Fin n, H = Relabel (EdgesOfMask n code) e) ∧
    (∀ a ∈ Representatives n, ∀ b ∈ Representatives n, a ≠ b →
      ∀ e : Fin n ≃ Fin n, Relabel (EdgesOfMask n a) e ≠ EdgesOfMask n b) := by
  sorry

end QuartetLinksChallenge
