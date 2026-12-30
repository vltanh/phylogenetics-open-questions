module

public import HeadComponents.Exterior
public import HeadComponents.Literal

@[expose] public section

open HeadComponents

namespace HeadComponentsChallenge

variable {α : Type*}

theorem local_taxa {c d : Core α} (h : Local α c d) : c.taxa = d.taxa := by
  exact HeadComponents.local_taxa h

theorem reach_valid_iff {c d : Core α} (h : Reach c d) : c.Valid ↔ d.Valid := by
  exact HeadComponents.reach_valid_iff h

theorem transfer_left (l r : List (HeadComponents.Tree α)) (a h : HeadComponents.Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨a :: l, r, h⟩ : Core α) ⟨l, a :: r, h⟩ := by
  exact HeadComponents.transfer_left l r a h hv

theorem swap_top_left (l r : List (HeadComponents.Tree α)) (a b h : HeadComponents.Tree α) :
    Reach (⟨a :: b :: l, r, h⟩ : Core α) ⟨b :: a :: l, r, h⟩ := by
  exact HeadComponents.swap_top_left l r a b h

theorem side_perm {l l' : List (HeadComponents.Tree α)} (p : l.Perm l') :
    ∀ (r : List (HeadComponents.Tree α)) (h : HeadComponents.Tree α),
      Reach (⟨l, r, h⟩ : Core α) ⟨l', r, h⟩ := by
  exact HeadComponents.side_perm p

theorem packed_perm {fs gs : List (HeadComponents.Tree α)} (p : fs.Perm gs) :
    ∀ (c d : Core α), Core.Packed fs c → Core.Packed gs d → c.Valid → d.Valid → Reach c d := by
  exact HeadComponents.packed_perm p

theorem flatten_core {c : Core α} (hc : c.Valid) :
    ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
      Core.Packed (xs.map HeadComponents.Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  exact HeadComponents.flatten_core hc

theorem core_connected_iff {c d : Core α} (hc : c.Valid) (hd : d.Valid) :
    Reach c d ↔ c.taxa = d.taxa := by
  exact HeadComponents.core_connected_iff hc hd

end HeadComponentsChallenge

namespace HeadComponentsChallenge.Tree

open HeadComponents.Tree
variable {α : Type*}

theorem iso_taxa {a b : HeadComponents.Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  exact HeadComponents.Tree.iso_taxa h

end HeadComponentsChallenge.Tree

namespace HeadComponentsChallenge.Network

open HeadComponents.Network
variable {α : Type*}

theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  exact HeadComponents.Network.connected_iff hN hM

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  exact HeadComponents.Network.connected_preserves_taxa h

theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  exact HeadComponents.Network.signature_test_correct hN hM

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
  exact HeadComponents.Literal.head_target_exhaustion E u v p h a b huv hpu hin hout

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  exact HeadComponents.Literal.reuse_injective v

theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  exact HeadComponents.Literal.reuse_range v z

theorem literal_rewire_eq [DecidableEq V] (E : HeadComponents.Literal.Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  exact HeadComponents.Literal.literal_rewire_eq E u v p h a b huv hpv hhv hav hbv hin hout

end HeadComponentsChallenge.Literal

namespace HeadComponentsChallenge.Literal.Rooted

open HeadComponents.Literal HeadComponents.Literal.Rooted
variable {V A : Type*}

theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  exact HeadComponents.Literal.Rooted.root_reaches G v hG x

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
  exact HeadComponents.Literal.Port.split_from_neighborhood G hG hinv houtv hinh houth

theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) := by
  exact HeadComponents.Literal.Port.swap_from_neighborhood G hG hinv houtv houtp r hr hva

theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x := by
  exact HeadComponents.Literal.Port.split_degrees K x

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x := by
  exact HeadComponents.Literal.Port.swap_degrees K x

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  exact HeadComponents.Literal.Port.split_exterior K x y hxp hxv hxh

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  exact HeadComponents.Literal.Port.swap_exterior K x y hxp hxv

end HeadComponentsChallenge.Literal.Port

namespace HeadComponentsChallenge.Literal

open HeadComponents.Literal HeadComponents.Literal.Port
variable {V I : Type*}

theorem precedence_iff (E : HeadComponents.Literal.Digraph V) (hr : Ranked E) (x y : V) :
    (∃ r : V → ℕ, (∀ i j, E i j → r i < r j) ∧ r x < r y) ↔
      ¬ Relation.ReflTransGen E y x := by
  exact HeadComponents.Literal.precedence_iff E hr x y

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
  exact HeadComponents.Literal.Port.swap_iff_no_path G hG hinv houtv houtp

end HeadComponentsChallenge.Literal.Port
