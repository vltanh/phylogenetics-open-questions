module

public import HeadComponents.Defs
public import HeadComponents.Coordinates
public import HeadComponents.LiteralDefs

@[expose] public section

open HeadComponents

namespace HeadComponentsChallenge

variable {α : Type*}

theorem local_taxa {c d : Core α} (h : Local α c d) : c.taxa = d.taxa := by
  sorry

theorem reach_valid_iff {c d : Core α} (h : Reach c d) : c.Valid ↔ d.Valid := by
  sorry

theorem transfer_left (l r : List (HeadComponents.Tree α)) (a h : HeadComponents.Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨a :: l, r, h⟩ : Core α) ⟨l, a :: r, h⟩ := by
  sorry

theorem swap_top_left (l r : List (HeadComponents.Tree α)) (a b h : HeadComponents.Tree α) :
    Reach (⟨a :: b :: l, r, h⟩ : Core α) ⟨b :: a :: l, r, h⟩ := by
  sorry

theorem side_perm {l l' : List (HeadComponents.Tree α)} (p : l.Perm l') :
    ∀ (r : List (HeadComponents.Tree α)) (h : HeadComponents.Tree α),
      Reach (⟨l, r, h⟩ : Core α) ⟨l', r, h⟩ := by
  sorry

theorem packed_perm {fs gs : List (HeadComponents.Tree α)} (p : fs.Perm gs) :
    ∀ (c d : Core α), Core.Packed fs c → Core.Packed gs d → c.Valid → d.Valid → Reach c d := by
  sorry

theorem flatten_core {c : Core α} (hc : c.Valid) :
    ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
      Core.Packed (xs.map HeadComponents.Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  sorry

theorem core_connected_iff {c d : Core α} (hc : c.Valid) (hd : d.Valid) :
    Reach c d ↔ c.taxa = d.taxa := by
  sorry

end HeadComponentsChallenge

namespace HeadComponentsChallenge.Tree

open HeadComponents.Tree
variable {α : Type*}

theorem iso_taxa {a b : HeadComponents.Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  sorry

end HeadComponentsChallenge.Tree

namespace HeadComponentsChallenge.Network

open HeadComponents.Network
variable {α : Type*}

theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  sorry

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  sorry

theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  sorry

end HeadComponentsChallenge.Network

namespace HeadComponentsChallenge.Literal

open HeadComponents.Literal
variable {V : Type*}

theorem head_target_exhaustion (E : HeadComponents.Literal.Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    withinTwo (subdivide (deleteArc E u v) a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  sorry

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  sorry

theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  sorry

theorem literal_rewire_eq [DecidableEq V] (E : HeadComponents.Literal.Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  sorry

end HeadComponentsChallenge.Literal

namespace HeadComponentsChallenge.Literal.Rooted

open HeadComponents.Literal HeadComponents.Literal.Rooted
variable {V A : Type*}

theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  sorry

end HeadComponentsChallenge.Literal.Rooted

namespace HeadComponentsChallenge.Literal.Port

open HeadComponents.Literal HeadComponents.Literal.Port
variable {I : Type*}
variable (K : HeadComponents.Literal.Digraph (Port I))

theorem split_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (hinh : ∀ x, G.edge x h ↔ x = v)
    (houth : ∀ y, G.edge h y ↔ y = a ∨ y = b) :
    Rooted.HeadMove G (G.withEdges (splitAfter G.edge)) := by
  sorry

theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) := by
  sorry

theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x := by
  sorry

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x := by
  sorry

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  sorry

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  sorry

end HeadComponentsChallenge.Literal.Port

namespace HeadComponentsChallenge.Literal

open HeadComponents.Literal HeadComponents.Literal.Port
variable {V I : Type*}

theorem precedence_iff (E : HeadComponents.Literal.Digraph V) (hr : Ranked E) (x y : V) :
    (∃ r : V → ℕ, (∀ i j, E i j → r i < r j) ∧ r x < r y) ↔
      ¬ Relation.ReflTransGen E y x := by
  sorry

end HeadComponentsChallenge.Literal

namespace HeadComponentsChallenge.Literal.Port

open HeadComponents.Literal HeadComponents.Literal.Port
variable {V I : Type*}

theorem swap_iff_no_path {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) ↔
      ¬ Relation.ReflTransGen G.edge a v := by
  sorry

end HeadComponentsChallenge.Literal.Port
