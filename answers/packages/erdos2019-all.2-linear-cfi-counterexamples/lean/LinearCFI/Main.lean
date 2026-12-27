import LinearCFI.Counts
import LinearCFI.Nonisomorphism
import LinearCFI.Switch

namespace LinearCFI
variable {m : ℕ}

theorem binary_network (c : Block m → Bool) : BinaryNetwork c where
  connected := graph_connected c
  labels_injective := labelVertex_injective
  leaf_degree := labelled_leaf_degree c
  internal_degree := internal_degree c
  bridges_pendant := bridge_has_label_endpoint c

/-- Every label other than the deleted one survives ordinary suppression. -/
theorem other_label_survives (x y : Label m) (hxy : y≠x) :
    Survives x (labelVertex y) := by
  constructor
  · intro h
    exact hxy (labelVertex_injective h)
  · intro h
    exact parent_not_label x ⟨y,h⟩

/-- The source graphs are simple binary phylogenetic networks, nonisomorphic
as uncoloured labelled graphs, with isomorphic ordinary leaf-deleted cards. -/
theorem linear_counterexamples (m : ℕ) :
    BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
    (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
    Fintype.card (Label m)=m+4 ∧ Fintype.card (Vertex m)=10*m+20 ∧
    (graph (evenCharge m)).edgeFinset.card=14*m+26 ∧
    (graph (oddCharge m)).edgeFinset.card=14*m+26 :=
  ⟨binary_network _, binary_network _, no_leaf_iso m,
    all_leaf_cards_isomorphic m, label_count m, vertex_count m,
    edge_count _, edge_count _⟩

/-- The family supplies a pair for every number of leaves at least four. -/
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
  refine ⟨r-4, ?_, binary_network _, binary_network _, no_leaf_iso _,
    all_leaf_cards_isomorphic _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [label_count]; omega
  · rw [vertex_count]; omega
  · rw [edge_count]; omega
  · rw [edge_count]; omega
  · rw [linear_excess]; omega
  · rw [linear_excess]; omega

end LinearCFI
