module

public import RawDeck

@[expose] public section

namespace RawDeckChallenge
open RawDeck

theorem indegree_card (G : Diagram) {x v : ℕ}
    (hv : v ∈ (card G x).vertices) : indegree (card G x) v = indegree G v := by
  exact RawDeck.indegree_card G hv

theorem outdegree_nonsuppress {x : ℕ} (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) (v : ℕ) :
    outdegree (card G x) v + (if G.leafParent x = v then 1 else 0) = outdegree G v := by
  exact RawDeck.outdegree_nonsuppress G hx hs v

theorem outdegree_suppress {x : ℕ} (G : Diagram) (hG : Valid G) (hx : x ∈ G.labels)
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

theorem sibling_parent_unchanged (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    (card G z).leafParent x = G.leafParent x ∧
      (card G z).leafParent y = G.leafParent y ∧
      (suppresses G z → G.leafParent z ≠ G.leafParent x) := by
  exact RawDeck.sibling_parent_unchanged G hx hy hz hxy hxz hyz hsib

theorem false_sibling_shape (G : Diagram) {x y z : ℕ}
    (hfalse : ¬ Siblings G x y) (hcard : Siblings (card G z) x y) :
    (suppresses G z ∧ G.leafParent z = G.leafParent x ∧
      predecessor G (G.leafParent z) = G.leafParent y) ∨
    (suppresses G z ∧ G.leafParent z = G.leafParent y ∧
      predecessor G (G.leafParent z) = G.leafParent x) := by
  exact RawDeck.false_sibling_shape G hfalse hcard

theorem witness_degrees (G : Diagram) (hG : Valid G) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    indegree (card G z) (G.leafParent x) = indegree G (G.leafParent x) ∧
    outdegree (card G z) (G.leafParent x) +
      (if G.leafParent z = G.leafParent x then 1 else 0) =
        outdegree G (G.leafParent x) := by
  exact RawDeck.witness_degrees G hG hx hy hz hxy hxz hyz hsib

theorem card_sink_only (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hz : outdegree (card G x) v = 0) :
    ¬ suppresses G x ∧ v = G.leafParent x ∧ outdegree G (G.leafParent x) = 1 := by
  exact RawDeck.card_sink_only G hG hx hv hz

theorem lift_retained {G H : Diagram} {e : Equiv.Perm ℕ} {x : ℕ}
    (_hG : Valid G) (_hH : Valid H) (hl : G.labels = H.labels)
    (hg : ¬ suppresses G x) (hh : ¬ suppresses H x)
    (he : IsIso e (card G x) (card H x))
    (hp : e (G.leafParent x) = H.leafParent x) : IsIso e G H := by
  exact RawDeck.lift_retained _hG _hH hl hg hh he hp

theorem lift_suppressed {G H : Diagram} {e : Equiv.Perm ℕ} {x y : ℕ}
    (hG : Valid G) (hH : Valid H) (hl : G.labels = H.labels)
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hxy : x ≠ y)
    (hgs : Siblings G x y) (hhs : Siblings H x y)
    (hsg : suppresses G x) (hsh : suppresses H x)
    (he : IsIso e (card G x) (card H x)) : Equivalent G H := by
  exact RawDeck.lift_suppressed hG hH hl hx hy hxy hgs hhs hsg hsh he

theorem sampled_witnesses (G : Diagram) (hG : Valid G) (D : Finset ℕ)
    (sub : D ⊆ G.labels) (size : 4 ≤ D.card) :
    (∃ x ∈ G.labels, ∃ v ∈ (card G x).vertices, outdegree (card G x) v = 0 ∧
      Determines G {x}) ∨
    ∃ x ∈ G.labels, ∃ y ∈ G.labels, ∃ z ∈ D, ∃ w ∈ D,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      Siblings (card G z) x y ∧ Siblings (card G w) x y ∧ Determines G {x,z,w} := by
  exact RawDeck.sampled_witnesses G hG D sub size

theorem toggle_accepts {n : ℕ} (i : Fin n) (w : Finset (Fin n)) (p : Bool) :
    accepts (!p) (toggle i w) ↔ accepts p w := by
  exact RawDeck.toggle_accepts i w p

theorem toggle_bit {n : ℕ} (i j : Fin n) (w : Finset (Fin n)) :
    bitAt (toggle i w) j = if j = i then !(bitAt w j) else bitAt w j := by
  exact RawDeck.toggle_bit i j w

theorem word_pair {n : ℕ} (h : 3 ≤ n) (i : Fin n) (b p : Bool) :
    ∃ w z : Finset (Fin n), w ≠ z ∧ accepts p w ∧ accepts p z ∧
      bitAt w i = b ∧ bitAt z i = b := by
  exact RawDeck.word_pair h i b p

theorem layered_reduced {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool)
    (obs : Site d → Fin n → Prop) :
    Reduced {layered d p with taxon := obs} := by
  exact RawDeck.layered_reduced h d p obs

theorem layered_admissible {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) (p : Bool) :
    Admissible (layered d p) := by
  exact RawDeck.layered_admissible h d hd p

theorem layered_profile {n : ℕ} (d : Fin n → ℕ) (p : Bool) :
    Profile (layered d p) d := by
  exact RawDeck.layered_profile d p

theorem separate_paths {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool) :
    Separate (layered d p) := by
  exact RawDeck.separate_paths h d p

theorem layered_shortcuts {n : ℕ} (d : Fin n → ℕ) (many : Plural d) (p : Bool) :
    ShortcutFree (layered d p) := by
  exact RawDeck.layered_shortcuts d many p

theorem swap_active {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u : Site d) :
    present d false u ↔ present d true (swapAt k u) := by
  exact RawDeck.swap_active d k u

theorem swap_edges {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u v : Site d) :
    link d false u v ↔ link d true (swapAt k u) (swapAt k v) := by
  exact RawDeck.swap_edges d k u v

theorem swap_taxa {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u : Site d) (i : Fin n)
    (hi : i ≠ k) :
    observes d u i ↔ observes d (swapAt k u) i := by
  exact RawDeck.swap_taxa d k u i hi

theorem layered_restrictions {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) :
    SameRestrictions (layered d false) (layered d true) := by
  exact RawDeck.layered_restrictions h d

theorem no_forward {n : ℕ} (d : Fin n → ℕ) (g : Site d → Site d) :
    ¬ Forward (layered d false) (layered d true) g := by
  exact RawDeck.no_forward d g

theorem prescribed_failure {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) :
    ∃ G H : Digraph d, Admissible G ∧ Admissible H ∧ Profile G d ∧ Profile H d ∧
      Separate G ∧ Separate H ∧ (Plural d → ShortcutFree G ∧ ShortcutFree H) ∧
      SameRestrictions G H ∧ ¬ WideIso G H := by
  exact RawDeck.prescribed_failure h d hd

end RawDeckChallenge
