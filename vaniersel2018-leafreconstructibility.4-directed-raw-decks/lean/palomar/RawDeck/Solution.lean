import RawDeck.Main

/-! The exact Challenge statements, proved from the source-reviewed proof draft.
This file never imports Challenge. Compilation and Comparator are pending. -/

namespace RawDeckChallenge
open RawDeck
variable {x : ℕ}

theorem indegree_card (G : Diagram) {x v : ℕ}
    (hv : v ∈ (card G x).vertices) : indegree (card G x) v = indegree G v := by
  exact RawDeck.indegree_card G hv

theorem outdegree_nonsuppress (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) (v : ℕ) :
    outdegree (card G x) v + (if G.leafParent x = v then 1 else 0) = outdegree G v := by
  exact RawDeck.outdegree_nonsuppress G hx hs v

theorem outdegree_suppress (G : Diagram) (hG : Valid G) (hx : x ∈ G.labels)
    (hs : suppresses G x) {v : ℕ} (hvp : v ≠ G.leafParent x) :
    outdegree (card G x) v = outdegree G v := by
  exact RawDeck.outdegree_suppress G hG hx hs hvp

theorem card_no_unary (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hi : indegree (card G x) v = 1) : outdegree (card G x) v ≠ 1 := by
  exact RawDeck.card_no_unary G hG hx hv hi

theorem terminal_alternative (G : Diagram) (hG : Valid G) (hn : G.labels.Nonempty) :
    (∃ x ∈ G.labels, outdegree G (G.leafParent x) = 1) ∨
      ∃ x ∈ G.labels, ∃ y ∈ G.labels, x ≠ y ∧ Siblings G x y := by
  exact RawDeck.terminal_alternative G hG hn

theorem siblings_survive (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    Siblings (card G z) x y := by
  exact RawDeck.siblings_survive G hx hy hz hxy hxz hyz hsib

theorem false_sibling_unique (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hfalse : ¬ Siblings G x y)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) : z = w := by
  exact RawDeck.false_sibling_unique G hG hx hy hz hw hxz hxw hyz hyw hfalse hc hd

theorem two_cards_recognize (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) :
    Siblings G x y := by
  exact RawDeck.two_cards_recognize G hG hx hy hz hw hxz hxw hyz hyw hzw hc hd

theorem detect_suppression (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (hsib : Siblings G x y) :
    suppresses G x ↔
      indegree (card G z) (G.leafParent x) = 1 ∧
      outdegree (card G z) (G.leafParent x) = 2 ∧
      outdegree (card G w) (G.leafParent x) = 2 := by
  exact RawDeck.detect_suppression G hG hx hy hz hw hxy hxz hxw hyz hyw hzw hsib

theorem one_card_determines (G : Diagram) (hG : Valid G) {x : ℕ}
    (hx : x ∈ G.labels) (ho : outdegree G (G.leafParent x) = 1) :
    Determines G {x} := by
  exact RawDeck.one_card_determines G hG hx ho

theorem sibling_three_cards (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hgs : Siblings G x y) : Determines G {x,z,w} := by
  exact RawDeck.sibling_three_cards G hG hx hy hz hw hxy hxz hxw hyz hyw hzw hgs

theorem three_card_reconstruction (G : Diagram) (hG : Valid G) (hn : 4 ≤ G.labels.card) :
    ∃ D : Finset ℕ, D ⊆ G.labels ∧ D.card ≤ 3 ∧ Determines G D := by
  exact RawDeck.three_card_reconstruction G hG hn

theorem full_deck_reconstruction (G H : Diagram) (hG : Valid G) (hH : Valid H)
    (hn : 4 ≤ G.labels.card) (hdeck : SameCards G H G.labels) : Equivalent G H := by
  exact RawDeck.full_deck_reconstruction G H hG hH hn hdeck

end RawDeckChallenge
