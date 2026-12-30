import BlockParsimony.Minima
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace BlockParsimony

variable {V E B C : Type*}

/-- The actual SimpleGraph tree-cardinality theorem gives the exact complement
size; there is no assumed surplus inequality in this lemma. -/
theorem spanning_tree_complement_card {W : Type*} [Fintype W] [DecidableEq W]
    (G S : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    (hsub : S ≤ G) (htree : S.IsTree) :
    (G.edgeFinset \ S.edgeFinset).card + Fintype.card W = G.edgeFinset.card + 1 := by
  classical
  have hcard := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hsub)
  have htreecard := htree.card_edgeFinset
  omega

/-- The native graph statement bounds any target subgraph by the ordinary
cycle-rank inequality for the block. -/
theorem graph_exchange_budget {W : Type*} [Fintype W] [DecidableEq W]
    (G S T : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    [Fintype T.edgeSet] (hS : S ≤ G) (hT : T ≤ G) (htree : S.IsTree)
    (k : ℕ) (hrank : G.edgeFinset.card + 1 ≤ Fintype.card W + k) :
    (T.edgeFinset \ S.edgeFinset).card ≤ k := by
  classical
  have hsub : T.edgeFinset \ S.edgeFinset ⊆ G.edgeFinset \ S.edgeFinset := by
    intro e he
    obtain ⟨heT, heS⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨SimpleGraph.edgeFinset_mono hT heT, heS⟩
  have hm := Finset.card_le_card hsub
  have hc := spanning_tree_complement_card G S hS htree
  omega

variable [DecidableEq E] [DecidableEq B] [DecidableEq C]

/-- A whole graph's certificate uses block vertex counts and exact reference
spanning-tree cardinalities, not any unknown parsimony values. -/
theorem certified_block_soft_ratio [Fintype E] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (vertices : B → ℕ)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (htrees : ∀ S ∈ family, ∀ b, (piece S label b).card + 1 = vertices b)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hrank : ∀ b, (piece Finset.univ label b).card + 1 ≤ vertices b + k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  apply soft_ratio N family T label hspan hcycle allowed k
  intro S hS b
  apply exchange_budget_of_complement label S T b k
  have hc := complement_card label S b
  have ht := htrees S hS b
  have hr := hrank b
  omega

/-- A changed incoming choice always enters a genuine indegree-at-least-two
vertex, with an explicit second edge witnessed by the reference choice. -/
theorem extra_head_is_reticulation [Fintype V] [Fintype E]
    (N : Incidence V E) (root : V) (S T : Finset E)
    (hS : SelectsParents N root S) (hT : SelectsParents N root T)
    (e : E) (he : e ∈ T \ S) : N.head e ∈ reticulations N := by
  classical
  obtain ⟨heT, heS⟩ := Finset.mem_sdiff.mp he
  obtain ⟨f, hfS, hfhead⟩ := hS.2.1 (N.head e) (hT.1 e heT)
  have hne : e ≠ f := by
    intro h
    subst f
    exact heS hfS
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Finset.one_lt_card.mpr ?_⟩
  refine ⟨e, ?_, f, ?_, hne⟩
  · simp [incoming]
  · simp [incoming, hfhead]

/-- At most one target edge can be charged to each reticulation in a piece. -/
theorem switching_piece_budget [Fintype V] [Fintype E]
    (N : Incidence V E) (root : V) (S T : Finset E)
    (hS : SelectsParents N root S) (hT : SelectsParents N root T)
    (label : E → B) (b : B) :
    (piece (T \ S) label b).card ≤ (pieceReticulations N label b).card := by
  classical
  apply Finset.card_le_card_of_injOn N.head
  · intro e he
    obtain ⟨hediff, helabel⟩ := Finset.mem_filter.mp he
    apply Finset.mem_inter.mpr
    refine ⟨extra_head_is_reticulation N root S T hS hT e hediff, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, helabel⟩, rfl⟩
  · intro e he f hf heq
    exact hT.2.2 e (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      f (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1 heq

/-- Rooted nonbinary switchings use a reticulation-vertex budget, even when
indegree is arbitrarily large. Graph connectivity/cycle conditions are explicit. -/
theorem switching_soft_ratio [Fintype V] [Fintype E] [Fintype B]
    (N : Incidence V E) (root : V) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : SelectsParents N root T)
    (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (hchoices : ∀ S ∈ family, SelectsParents N root S)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hk : ∀ b, (pieceReticulations N label b).card ≤ k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  apply soft_ratio N family T label hspan hcycle allowed k
  intro S hS b
  exact (switching_piece_budget N root S T (hchoices S hS) hT label b).trans (hk b)

end BlockParsimony
