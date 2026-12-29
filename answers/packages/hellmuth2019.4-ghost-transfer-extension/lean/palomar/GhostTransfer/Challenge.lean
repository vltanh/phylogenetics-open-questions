module

public import GhostTransfer.ForkData
public import GhostTransfer.GridData

set_option autoImplicit false

@[expose] public section

namespace GhostTransferChallenge
open GhostTransfer Finset
open scoped Classical

theorem vertical_leaf {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : V) : ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
  sorry

theorem gene_edge_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    (geneTime I) u < (geneTime I) v := by
  sorry

theorem contemporary {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {W : Type} [Fintype W] (N : Host W S) (μ : V → Locus W)
    (γ : V → ℚ) (L : V → W × W) (ok : N.Standard) (r : Dated I N μ γ L)
    {v : V} (h : I.crossed v = true) :
    ∃ e, μ (I.parent v) = .inr e ∧ N.arcDay e (γ (I.parent v)) ∧
      N.arcDay (L v) (γ (I.parent v)) ∧ ¬ N.above (.inr e) (.inr (L v)) ∧
      ¬ N.above (.inr (L v)) (.inr e) := by
  sorry

theorem leaf_safe {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {W : Type} (N : Host W S) (μ : V → Locus W)
    (leaves : ∀ v, I.event v = .leaf → μ v = .inl (N.tip (I.species v)))
    (vertical : ∀ u v, Relation.TransGen (VEdge I) u v → N.above (μ u) (μ v))
    (cross : ∀ v, I.crossed v = true → ¬ N.above (μ (I.parent v)) (μ v)) : Safe I := by
  sorry

theorem fork_standard {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : (Forks.net I).Standard := by
  sorry

theorem fork_count {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) :
    (Forks.net I).hybrids.card = 2 * Fintype.card S ∧
    (Forks.net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  sorry

theorem fork_exact_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : ExactSupport I (Forks.net I) (Forks.image I) := by
  sorry

theorem fork_incomparable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (safe : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ (Forks.net I).above (Forks.image I (I.parent v)) (Forks.image I v) ∧
    ¬ (Forks.net I).above (Forks.image I v) (Forks.image I (I.parent v)) := by
  sorry

theorem fork_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (safe : Safe I) :
    Dated I (Forks.net I) (Forks.image I) (geneTime I) (Forks.arrival I) ∧
      ∀ u v, Relation.TransGen (VEdge I) u v → Forks.image I u ≠ Forks.image I v := by
  sorry

theorem fork_construction {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (safe : Safe I) :
    (Forks.net I).Standard ∧ Dated I (Forks.net I) (Forks.image I) (geneTime I) (Forks.arrival I) ∧
      ExactSupport I (Forks.net I) (Forks.image I) ∧
      (∀ u v, Relation.TransGen (VEdge I) u v → Forks.image I u ≠ Forks.image I v) ∧
      (Forks.net I).hybrids.card = 2 * Fintype.card S ∧
      (Forks.net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  sorry

theorem possible_iff {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : Possible I ↔ Safe I := by
  sorry

theorem core_exists {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : Nonempty (Core I) := by
  sorry

theorem support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Core I) (u : V) (s : S) : Support I u s ↔ signal I (A.front u) s := by
  sorry

theorem diverse_kept {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Core I) (d : Diverse I) {u : V} (hu : I.event u = .speciation) :
    Retain I A.front u := by
  sorry

theorem sketch_exists {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : Nonempty (Sketch I) := by
  sorry

theorem regular {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (hs : 2 ≤ Fintype.card S) : A.host.Regular := by
  sorry

theorem rank_bound {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) :
    A.host.hybrids.card ≤ (shared I).card ∧
    A.host.excess = (∑ s, (A.sources s).card) - Fintype.card S ∧
    A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  sorry

theorem ancestral {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    A.host.above (A.image u) (A.image v) ∧
    (A.image u = A.image v → ∃ e, A.image u = .inr e) := by
  sorry

theorem exact_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) : ExactSupport I A.host A.image := by
  sorry

theorem separate {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) {u v : V} (h : ∀ s, ¬(Support I u s ∧ Support I v s)) :
    ¬ A.host.above (A.image u) (A.image v) := by
  sorry

theorem across {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) (a : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ A.host.above (A.image (I.parent v)) (A.image v) ∧
    ¬ A.host.above (A.image v) (A.image (I.parent v)) := by
  sorry

theorem dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) (a : Safe I) :
    Dated I A.host A.image (geneTime I) A.incoming := by
  sorry

theorem simple_extension {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  sorry

theorem two_species {W S : Type} [Fintype W] [Fintype S] (N : Host W S) (ok : N.Regular) {z : W} (m : z ∈ N.nodes)
    (b : 2 ≤ (N.nexts z).card) :
    ∃ s t, N.path z (N.tip s) ∧ N.path z (N.tip t) ∧ s ≠ t := by
  sorry

theorem need_diversity {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (h : Realizable I) : Diverse I := by
  sorry

theorem simple_iff {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) :
    Realizable I ↔ Safe I ∧ Diverse I := by
  sorry

theorem observed_safe {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) : Safe I := by
  sorry

theorem observed_diverse {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) : Diverse I := by
  sorry

theorem observed_simple {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  sorry

theorem cut_bound {W S : Type} [Fintype W] [Fintype S] (N : Host W S) (ok : N.Endpoints) (s : S) (T : Finset W)
    (disj : Disjoint T (N.sole s)) (sub : T ⊆ (N.sole s).biUnion N.prev) :
    T.card - 1 ≤ N.contribution s := by
  sorry

theorem force_sources {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]
    {I : Input V S} {N : Host W S} {μ : V → Locus W} (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    {s : S} {R : Finset V} (w : Witness I s R) : R.card - 1 ≤ N.contribution s := by
  sorry

theorem lower_bound {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]
    {I : Input V S} {N : Host W S} {μ : V → Locus W} (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    (T : Finset S) (R : S → Finset V)
    (w : ∀ s ∈ T, Witness I s (R s)) (big : ∀ s ∈ T, 2 ≤ (R s).card) :
    T.card ≤ N.hybrids.card ∧ (∑ s ∈ T, ((R s).card - 1)) ≤ N.excess := by
  sorry

theorem sharp_lower {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (d : Diverse I) (h : Saturated I) {W : Type} [Fintype W] (N : Host W S)
    (μ : V → Locus W)
    (ok : N.Endpoints) (faith : ExactSupport I N μ) :
    (shared I).card ≤ N.hybrids.card ∧ Fintype.card (Leaf I) - Fintype.card S ≤ N.excess := by
  sorry

theorem optimal {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) (sat : Saturated I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = (shared I).card ∧
      A.host.excess = Fintype.card (Leaf I) - Fintype.card S ∧
      ∀ (W : Type) [Fintype W] (N : Host W S) (μ : V → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  sorry

theorem grid_sharp {K : Type} [Fintype K] [DecidableEq K] (z : K) (h : 2 ≤ Fintype.card K) :
    let I := Grid.family z
    Observed I ∧ Saturated I ∧
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = 4 * Fintype.card K ∧
      A.host.excess = 4 * Fintype.card K * (Fintype.card K - 1) ∧
      ∀ (W : Type) [Fintype W] (N : Host W (Grid.Species K)) (μ : Grid.Gene K → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  sorry

theorem reticulation_exact {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : (reticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  sorry

theorem hybrid_bound {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : Fintype.card (Repeated I) ≤ Fintype.card S := by
  sorry

theorem network_valid {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) : (NetworkValid I) := by
  sorry

theorem graph_reticulation_exact {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : (graphReticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  sorry

theorem internal_path {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u v : (Inner I)) (h : (Reach I) (.inner u) (.inner v)) :
    (VReach I) u.val v.val := by
  sorry

theorem tip_reachable_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : (Inner I)) (s : S)
    (h : (Reach I) (.inner u) (.tip s)) : (Support I) u.val s := by
  sorry

theorem original_to_place {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (v : V) : (PReach I) (.inr (.original v)) ((place I) v) := by
  sorry

theorem vertical_ancestry {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v := by
  sorry

theorem ghost_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : V) (s : S) :
    (Reach I) ((phead I) ((place I) u)) (.tip s) ↔ Support I u s := by
  sorry

theorem speciation_reconciliation {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) {u : V}
    (hu : I.event u = .speciation) :
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w)) := by
  sorry

theorem transfer_incomparable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) (v : (Transfer I)) :
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val)) := by
  sorry

theorem arc_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (a : Arc I) : (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a) := by
  sorry

theorem event_inside {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : (Inside I) (.original v) ((geneTime I) v) := by
  sorry

theorem transfer_landing_overlap {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (v : (Transfer I)) :
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val)) := by
  sorry

theorem reconciliation_valid {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) : (ReconciliationValid I) := by
  sorry

theorem universal_extension {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) :
    (NetworkValid I) ∧ (ReconciliationValid I) ∧
    Fintype.card (Repeated I) ≤ Fintype.card S ∧
    (graphReticulation I) = Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  sorry

end GhostTransferChallenge
