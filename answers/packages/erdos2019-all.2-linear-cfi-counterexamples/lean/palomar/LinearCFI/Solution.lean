import LinearCFI.Main

/-! Exact challenge signatures; proofs from the source library. -/
namespace LinearCFIChallenge
open LinearCFI
open scoped BigOperators
variable {m : ℕ}

theorem graph_connected (c : Block m → Bool) : (graph c).Connected := by
  exact LinearCFI.graph_connected c

theorem internal_edge_bypass (c : Block m → Bool) (u w : Vertex m)
    (hadj : Adj c u w) (hu : ¬ IsLabel u) (hw : ¬ IsLabel w) :
    ((graph c).deleteEdges {s(u,w)}).Reachable u w := by
  exact LinearCFI.internal_edge_bypass c u w hadj hu hw

theorem degree_by_label (c : Block m → Bool) (u : Vertex m) :
    (graph c).degree u = if IsLabel u then 1 else 3 := by
  exact LinearCFI.degree_by_label c u

theorem vertex_count (m : ℕ) : Fintype.card (Vertex m)=10*m+20 := by
  exact LinearCFI.vertex_count m

theorem label_count (m : ℕ) : Fintype.card (Label m)=m+4 := by
  exact LinearCFI.label_count m

theorem edge_count (c : Block m → Bool) : (graph c).edgeFinset.card=14*m+26 := by
  exact LinearCFI.edge_count c

theorem linear_excess (c : Block m → Bool) :
    (graph c).edgeFinset.card - Fintype.card (Vertex m)=4*(m+4)-10 := by
  exact LinearCFI.linear_excess c

theorem local_card_switch : ∀ l r c d k a b z,
    ValidFlips l r c d k a b z → ∀ u v,
      LocalCardAdj l r c k u v ↔
        LocalCardAdj l r d k (permSlot a b z u) (permSlot a b z v) := by
  exact LinearCFI.local_card_switch

theorem suppressed_edge_is_new (c : Block m → Bool) (x : Label m)
    (u v : CardVertex m x) (huv : u≠v)
    (hu : Adj c u.1 (leafParent x)) (hv : Adj c (leafParent x) v.1) :
    ¬ Adj c u.1 v.1 := by
  exact LinearCFI.suppressed_edge_is_new c x u v huv hu hv

theorem all_leaf_cards_isomorphic (m : ℕ) :
    ∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x) := by
  exact LinearCFI.all_leaf_cards_isomorphic m

theorem no_leaf_iso (m : ℕ) :
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) := by
  exact LinearCFI.no_leaf_iso m

theorem binary_network (c : Block m → Bool) : BinaryNetwork c := by
  exact LinearCFI.binary_network c

theorem other_label_survives (x y : Label m) (hxy : y≠x) :
    Survives x (labelVertex y) := by
  exact LinearCFI.other_label_survives x y hxy

theorem linear_counterexamples (m : ℕ) :
    BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
    (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
    Fintype.card (Label m)=m+4 ∧ Fintype.card (Vertex m)=10*m+20 ∧
    (graph (evenCharge m)).edgeFinset.card=14*m+26 ∧
    (graph (oddCharge m)).edgeFinset.card=14*m+26 := by
  exact LinearCFI.linear_counterexamples m

theorem every_leaf_count (r : ℕ) (hr : 4≤r) :
    ∃ m : ℕ, Fintype.card (Label m)=r ∧
      BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
      ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
      (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
      Fintype.card (Vertex m)=10*r-20 ∧
      (graph (evenCharge m)).edgeFinset.card=14*r-30 ∧
      (graph (oddCharge m)).edgeFinset.card=14*r-30 ∧
      (graph (evenCharge m)).edgeFinset.card-Fintype.card (Vertex m)=4*r-10 ∧
      (graph (oddCharge m)).edgeFinset.card-Fintype.card (Vertex m)=4*r-10 := by
  exact LinearCFI.every_leaf_count r hr

end LinearCFIChallenge
