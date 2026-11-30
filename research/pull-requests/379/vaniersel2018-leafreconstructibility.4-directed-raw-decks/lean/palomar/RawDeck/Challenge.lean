import Mathlib

open scoped BigOperators

/-! Independent raw-deck theorem statements. The deliberate placeholders here
are excluded from the proof library and must never be imported by Solution. -/

-- BEGIN SHARED DEFINITIONS
namespace RawDeck

structure Diagram where
  vertices : Finset ℕ
  labels : Finset ℕ
  parents : ℕ → Multiset ℕ
  leafParent : ℕ → ℕ

def coreParents (G : Diagram) : Multiset ℕ := ∑ v ∈ G.vertices, G.parents v
def leafParents (G : Diagram) : Multiset ℕ := ∑ x ∈ G.labels, {G.leafParent x}
def allParents (G : Diagram) : Multiset ℕ := coreParents G + leafParents G
def indegree (G : Diagram) (v : ℕ) : ℕ := (G.parents v).card
def outdegree (G : Diagram) (v : ℕ) : ℕ := (allParents G).count v
def children (G : Diagram) (v : ℕ) : Finset ℕ :=
  G.labels.filter (fun x => G.leafParent x = v)

structure Valid (G : Diagram) : Prop where
  parent_mem : ∀ x ∈ G.labels, G.leafParent x ∈ G.vertices
  internal_mem : ∀ v ∈ G.vertices, ∀ u ∈ G.parents v, u ∈ G.vertices
  outside : ∀ v ∉ G.vertices, G.parents v = 0
  no_sink : ∀ v ∈ G.vertices, 0 < outdegree G v
  no_unary : ∀ v ∈ G.vertices, indegree G v = 1 → outdegree G v ≠ 1
  acyclic : ∃ height : ℕ → ℕ,
    ∀ v ∈ G.vertices, ∀ u ∈ G.parents v, height u < height v

def Rooted (G : Diagram) : Prop :=
  ∃ r ∈ G.vertices, indegree G r = 0 ∧
    ∀ v ∈ G.vertices, indegree G v = 0 → v = r

noncomputable def predecessor (G : Diagram) (v : ℕ) : ℕ :=
  if h : (G.parents v).card = 1 then
    Classical.choose (Multiset.card_eq_one.mp h)
  else 0

def suppresses (G : Diagram) (x : ℕ) : Prop :=
  indegree G (G.leafParent x) = 1 ∧ outdegree G (G.leafParent x) = 2

def redirect (p q v : ℕ) : ℕ := if v = p then q else v

noncomputable def card (G : Diagram) (x : ℕ) : Diagram := by
  classical
  exact
    let p := G.leafParent x
    let q := predecessor G p
    let S := if suppresses G x then G.vertices.erase p else G.vertices
    { vertices := S
      labels := G.labels.erase x
      parents := fun v => if v ∈ S then
        if suppresses G x then (G.parents v).map (redirect p q)
        else G.parents v
        else 0
      leafParent := fun y => if suppresses G x then redirect p q (G.leafParent y)
        else G.leafParent y }

def Siblings (G : Diagram) (x y : ℕ) : Prop :=
  G.leafParent x = G.leafParent y

structure IsIso (e : Equiv.Perm ℕ) (G H : Diagram) : Prop where
  vertices : ∀ v, v ∈ G.vertices ↔ e v ∈ H.vertices
  labels : G.labels = H.labels
  parents : ∀ v ∈ G.vertices, (G.parents v).map e = H.parents (e v)
  leafParent : ∀ x ∈ G.labels, e (G.leafParent x) = H.leafParent x

def Equivalent (G H : Diagram) : Prop := ∃ e, IsIso e G H

def SameCards (G H : Diagram) (D : Finset ℕ) : Prop :=
  G.labels = H.labels ∧ ∀ x ∈ D, Equivalent (card G x) (card H x)

def Determines (G : Diagram) (D : Finset ℕ) : Prop :=
  ∀ H : Diagram, Valid H → SameCards G H D → Equivalent G H

def remainder (G : Diagram) (x : ℕ) : Multiset ℕ :=
  (∑ v ∈ G.vertices.erase (G.leafParent x), G.parents v) +
    ∑ y ∈ G.labels.erase x, {G.leafParent y}

end RawDeck
-- END SHARED DEFINITIONS

namespace RawDeckChallenge
open RawDeck
variable {x : ℕ}

theorem indegree_card (G : Diagram) {x v : ℕ}
    (hv : v ∈ (card G x).vertices) : indegree (card G x) v = indegree G v := by
  sorry

theorem outdegree_nonsuppress (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) (v : ℕ) :
    outdegree (card G x) v + (if G.leafParent x = v then 1 else 0) = outdegree G v := by
  sorry

theorem outdegree_suppress (G : Diagram) (hG : Valid G) (hx : x ∈ G.labels)
    (hs : suppresses G x) {v : ℕ} (hvp : v ≠ G.leafParent x) :
    outdegree (card G x) v = outdegree G v := by
  sorry

theorem card_no_unary (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hi : indegree (card G x) v = 1) : outdegree (card G x) v ≠ 1 := by
  sorry

theorem terminal_alternative (G : Diagram) (hG : Valid G) (hn : G.labels.Nonempty) :
    (∃ x ∈ G.labels, outdegree G (G.leafParent x) = 1) ∨
      ∃ x ∈ G.labels, ∃ y ∈ G.labels, x ≠ y ∧ Siblings G x y := by
  sorry

theorem siblings_survive (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    Siblings (card G z) x y := by
  sorry

theorem false_sibling_unique (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hfalse : ¬ Siblings G x y)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) : z = w := by
  sorry

theorem two_cards_recognize (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) :
    Siblings G x y := by
  sorry

theorem detect_suppression (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (hsib : Siblings G x y) :
    suppresses G x ↔
      indegree (card G z) (G.leafParent x) = 1 ∧
      outdegree (card G z) (G.leafParent x) = 2 ∧
      outdegree (card G w) (G.leafParent x) = 2 := by
  sorry

theorem one_card_determines (G : Diagram) (hG : Valid G) {x : ℕ}
    (hx : x ∈ G.labels) (ho : outdegree G (G.leafParent x) = 1) :
    Determines G {x} := by
  sorry

theorem sibling_three_cards (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hgs : Siblings G x y) : Determines G {x,z,w} := by
  sorry

theorem three_card_reconstruction (G : Diagram) (hG : Valid G) (hn : 4 ≤ G.labels.card) :
    ∃ D : Finset ℕ, D ⊆ G.labels ∧ D.card ≤ 3 ∧ Determines G D := by
  sorry

theorem full_deck_reconstruction (G H : Diagram) (hG : Valid G) (hH : Valid H)
    (hn : 4 ≤ G.labels.card) (hdeck : SameCards G H G.labels) : Equivalent G H := by
  sorry

end RawDeckChallenge
