import BlockParsimony.Main

namespace BlockParsimonyChallenge
open BlockParsimony
open scoped BigOperators
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]
variable {N : Incidence V E} {S T : Finset E} {label : E → B}

theorem walk_loop_erasure {u v : V} (p : Walk N u v) :
    ∃ q : Walk N u v, q.IsPath ∧ q.edges ⊆ p.edges := by
  exact BlockParsimony.Walk.exists_path p

theorem edge_connected_in_piece (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (e : E) :
    ∃ p : Walk N (N.tail e) (N.head e), p.edges ⊆ piece S label (label e) := by
  exact BlockParsimony.edge_connected_in_piece hspan hcycle e

theorem lift_piece_walk (hspan : Spans N S) (hcycle : CycleRespecting N label)
    {u v : V} (p : Walk N u v) (b : B)
    (hp : ∀ e ∈ p.edges, label e = b) :
    ∃ q : Walk N u v, q.edges ⊆ piece S label b := by
  exact BlockParsimony.lift_piece_walk hspan hcycle p b hp

theorem zero_piece_transfer (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (b : B)
    (hzero : localScore N S label b x = 0) : localScore N T label b x = 0 := by
  exact BlockParsimony.zero_piece_transfer hspan hcycle x b hzero

theorem local_exchange_bound (x : V → C) (b : B) :
    localScore N T label b x ≤
      localScore N S label b x + (piece (T \ S) label b).card := by
  exact BlockParsimony.local_exchange_bound x b

theorem piecewise_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (budget : B → ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ budget b) :
    score N T x ≤ ∑ b, (budget b + 1) * localScore N S label b x := by
  exact BlockParsimony.piecewise_ratio hspan hcycle x budget hbudget

theorem coloring_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (k : ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ k) :
    score N T x ≤ (k + 1) * score N S x := by
  exact BlockParsimony.coloring_ratio hspan hcycle x k hbudget

theorem complement_card [Fintype E] (label : E → B) (S : Finset E) (b : B) :
    (piece (Finset.univ \ S) label b).card + (piece S label b).card =
      (piece Finset.univ label b).card := by
  exact BlockParsimony.complement_card label S b

theorem soft_interval [Fintype B] (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : T ∈ family) (label : E → B)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    softScore N family allowed ≤ parsimony N T allowed ∧
      parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  exact BlockParsimony.soft_interval N family T hT label hspan hcycle allowed k hbudget

theorem alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤
      (k + 1) * independentScore N family allowed weight := by
  exact BlockParsimony.alignment_ratio N family T label hspan hcycle allowed weight k hbudget

theorem independent_le_common {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (allowed : I → V → Set C) [∀ i, Nonempty (Colorings (allowed i))]
    (weight : I → ℕ) :
    independentScore N family allowed weight ≤ commonScore N family allowed weight := by
  exact BlockParsimony.independent_le_common N family allowed weight

theorem common_alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤ (k + 1) * commonScore N family allowed weight := by
  exact BlockParsimony.common_alignment_ratio N family T label hspan hcycle allowed weight k hbudget

theorem spanning_tree_complement_card {W : Type*} [Fintype W] [DecidableEq W]
    (G S : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    (hsub : S ≤ G) (htree : S.IsTree) :
    (G.edgeFinset \ S.edgeFinset).card + Fintype.card W = G.edgeFinset.card + 1 := by
  exact BlockParsimony.spanning_tree_complement_card G S hsub htree

theorem graph_exchange_budget {W : Type*} [Fintype W] [DecidableEq W]
    (G S T : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    [Fintype T.edgeSet] (hS : S ≤ G) (hT : T ≤ G) (htree : S.IsTree)
    (k : ℕ) (hrank : G.edgeFinset.card + 1 ≤ Fintype.card W + k) :
    (T.edgeFinset \ S.edgeFinset).card ≤ k := by
  exact BlockParsimony.graph_exchange_budget G S T hS hT htree k hrank

theorem certified_block_soft_ratio [Fintype E] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (vertices : B → ℕ)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (htrees : ∀ S ∈ family, ∀ b, (piece S label b).card + 1 = vertices b)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hrank : ∀ b, (piece Finset.univ label b).card + 1 ≤ vertices b + k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  exact BlockParsimony.certified_block_soft_ratio N family T label vertices hspan hcycle htrees allowed k hrank

theorem switching_piece_budget [Fintype V] [Fintype E]
    (N : Incidence V E) (root : V) (S T : Finset E)
    (hS : SelectsParents N root S) (hT : SelectsParents N root T)
    (label : E → B) (b : B) :
    (piece (T \ S) label b).card ≤ (pieceReticulations N label b).card := by
  exact BlockParsimony.switching_piece_budget N root S T hS hT label b

theorem switching_soft_ratio [Fintype V] [Fintype E] [Fintype B]
    (N : Incidence V E) (root : V) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : SelectsParents N root T)
    (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (hchoices : ∀ S ∈ family, SelectsParents N root S)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hk : ∀ b, (pieceReticulations N label b).card ≤ k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  exact BlockParsimony.switching_soft_ratio N root family T hT label hspan hcycle hchoices allowed k hk

theorem fan_good_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanGoodEdges i₀) := by
  exact BlockParsimony.fan_good_spans i₀

theorem fan_bad_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanBadEdges i₀) := by
  exact BlockParsimony.fan_bad_spans i₀

theorem fan_exact_scores {q : ℕ} (i₀ : Fin q)
    [Nonempty (Colorings (fanAllowed (q := q)))] :
    parsimony (fan q) (fanGoodEdges i₀) fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed = q := by
  exact BlockParsimony.fan_exact_scores i₀

theorem fan_sharp_family {q : ℕ} (i₀ : Fin q) (family : Finset (Finset (FanEdge q)))
    [Nonempty (Members family)] [Nonempty (Colorings (fanAllowed (q := q)))]
    (hspan : ∀ S ∈ family, Spans (fan q) S) (hgood : fanGoodEdges i₀ ∈ family) :
    softScore (fan q) family fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed =
        q * softScore (fan q) family fanAllowed := by
  exact BlockParsimony.fan_sharp_family i₀ family hspan hgood

end BlockParsimonyChallenge
