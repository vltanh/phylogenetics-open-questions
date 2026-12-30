module

public import RawDeck.Defs
public import RawDeck.ParityDefs

@[expose] public section

namespace RawDeckChallenge
open RawDeck

theorem indegree_card (G : Diagram) {x v : ℕ}
    (hv : v ∈ (card G x).vertices) : indegree (card G x) v = indegree G v := by
  sorry

theorem outdegree_nonsuppress {x : ℕ} (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) (v : ℕ) :
    outdegree (card G x) v + (if G.leafParent x = v then 1 else 0) = outdegree G v := by
  sorry

theorem outdegree_suppress {x : ℕ} (G : Diagram) (hG : Valid G) (hx : x ∈ G.labels)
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

theorem sibling_parent_unchanged (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    (card G z).leafParent x = G.leafParent x ∧
      (card G z).leafParent y = G.leafParent y ∧
      (suppresses G z → G.leafParent z ≠ G.leafParent x) := by
  sorry

theorem false_sibling_shape (G : Diagram) {x y z : ℕ}
    (hfalse : ¬ Siblings G x y) (hcard : Siblings (card G z) x y) :
    (suppresses G z ∧ G.leafParent z = G.leafParent x ∧
      predecessor G (G.leafParent z) = G.leafParent y) ∨
    (suppresses G z ∧ G.leafParent z = G.leafParent y ∧
      predecessor G (G.leafParent z) = G.leafParent x) := by
  sorry

theorem witness_degrees (G : Diagram) (hG : Valid G) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    indegree (card G z) (G.leafParent x) = indegree G (G.leafParent x) ∧
    outdegree (card G z) (G.leafParent x) +
      (if G.leafParent z = G.leafParent x then 1 else 0) =
        outdegree G (G.leafParent x) := by
  sorry

theorem card_sink_only (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hz : outdegree (card G x) v = 0) :
    ¬ suppresses G x ∧ v = G.leafParent x ∧ outdegree G (G.leafParent x) = 1 := by
  sorry

theorem lift_retained {G H : Diagram} {e : Equiv.Perm ℕ} {x : ℕ}
    (_hG : Valid G) (_hH : Valid H) (hl : G.labels = H.labels)
    (hg : ¬ suppresses G x) (hh : ¬ suppresses H x)
    (he : IsIso e (card G x) (card H x))
    (hp : e (G.leafParent x) = H.leafParent x) : IsIso e G H := by
  sorry

theorem lift_suppressed {G H : Diagram} {e : Equiv.Perm ℕ} {x y : ℕ}
    (hG : Valid G) (hH : Valid H) (hl : G.labels = H.labels)
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hxy : x ≠ y)
    (hgs : Siblings G x y) (hhs : Siblings H x y)
    (hsg : suppresses G x) (hsh : suppresses H x)
    (he : IsIso e (card G x) (card H x)) : Equivalent G H := by
  sorry

theorem sampled_witnesses (G : Diagram) (hG : Valid G) (D : Finset ℕ)
    (sub : D ⊆ G.labels) (size : 4 ≤ D.card) :
    (∃ x ∈ G.labels, ∃ v ∈ (card G x).vertices, outdegree (card G x) v = 0 ∧
      Determines G {x}) ∨
    ∃ x ∈ G.labels, ∃ y ∈ G.labels, ∃ z ∈ D, ∃ w ∈ D,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      Siblings (card G z) x y ∧ Siblings (card G w) x y ∧ Determines G {x,z,w} := by
  sorry

theorem toggle_accepts {n : ℕ} (i : Fin n) (w : Finset (Fin n)) (p : Bool) :
    accepts (!p) (toggle i w) ↔ accepts p w := by
  sorry

theorem toggle_bit {n : ℕ} (i j : Fin n) (w : Finset (Fin n)) :
    bitAt (toggle i w) j = if j = i then !(bitAt w j) else bitAt w j := by
  sorry

theorem word_pair {n : ℕ} (h : 3 ≤ n) (i : Fin n) (b p : Bool) :
    ∃ w z : Finset (Fin n), w ≠ z ∧ accepts p w ∧ accepts p z ∧
      bitAt w i = b ∧ bitAt z i = b := by
  sorry

theorem layered_reduced {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool)
    (obs : Site d → Fin n → Prop) :
    Reduced {layered d p with taxon := obs} := by
  sorry

theorem layered_admissible {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) (p : Bool) :
    Admissible (layered d p) := by
  sorry

theorem layered_profile {n : ℕ} (d : Fin n → ℕ) (p : Bool) :
    Profile (layered d p) d := by
  sorry

theorem separate_paths {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool) :
    Separate (layered d p) := by
  sorry

theorem layered_shortcuts {n : ℕ} (d : Fin n → ℕ) (many : Plural d) (p : Bool) :
    ShortcutFree (layered d p) := by
  sorry

theorem swap_active {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u : Site d) :
    present d false u ↔ present d true (swapAt k u) := by
  sorry

theorem swap_edges {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u v : Site d) :
    link d false u v ↔ link d true (swapAt k u) (swapAt k v) := by
  sorry

theorem swap_taxa {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (u : Site d) (i : Fin n)
    (hi : i ≠ k) :
    observes d u i ↔ observes d (swapAt k u) i := by
  sorry

theorem layered_restrictions {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) :
    SameRestrictions (layered d false) (layered d true) := by
  sorry

theorem no_forward {n : ℕ} (d : Fin n → ℕ) (g : Site d → Site d) :
    ¬ Forward (layered d false) (layered d true) g := by
  sorry

theorem prescribed_failure {n : ℕ} (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) :
    ∃ G H : Digraph d, Admissible G ∧ Admissible H ∧ Profile G d ∧ Profile H d ∧
      Separate G ∧ Separate H ∧ (Plural d → ShortcutFree G ∧ ShortcutFree H) ∧
      SameRestrictions G H ∧ ¬ WideIso G H := by
  sorry

end RawDeckChallenge
