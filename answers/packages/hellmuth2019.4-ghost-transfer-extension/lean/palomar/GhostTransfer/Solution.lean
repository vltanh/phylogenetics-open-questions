module

public import GhostTransfer

set_option autoImplicit false

@[expose] public section

namespace GhostTransferChallenge
open GhostTransfer Finset
open scoped Classical

theorem vertical_leaf {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : V) : ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
  exact GhostTransfer.vertical_leaf I u

theorem gene_edge_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    (geneTime I) u < (geneTime I) v := by
  exact GhostTransfer.gene_edge_dated I hr hp

theorem contemporary {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {W : Type} [Fintype W] (N : Host W S) (μ : V → Locus W)
    (γ : V → ℚ) (L : V → W × W) (ok : N.Standard) (r : Dated I N μ γ L)
    {v : V} (h : I.crossed v = true) :
    ∃ e, μ (I.parent v) = .inr e ∧ N.arcDay e (γ (I.parent v)) ∧
      N.arcDay (L v) (γ (I.parent v)) ∧ ¬ N.above (.inr e) (.inr (L v)) ∧
      ¬ N.above (.inr (L v)) (.inr e) := by
  exact GhostTransfer.contemporary I N μ γ L ok r h

theorem leaf_safe {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {W : Type} (N : Host W S) (μ : V → Locus W)
    (leaves : ∀ v, I.event v = .leaf → μ v = .inl (N.tip (I.species v)))
    (vertical : ∀ u v, Relation.TransGen (VEdge I) u v → N.above (μ u) (μ v))
    (cross : ∀ v, I.crossed v = true → ¬ N.above (μ (I.parent v)) (μ v)) : Safe I := by
  exact GhostTransfer.leaf_safe I N μ leaves vertical cross

theorem fork_standard {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : (Forks.net I).Standard := by
  exact GhostTransfer.Forks.standard I hs

theorem fork_count {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) :
    (Forks.net I).hybrids.card = 2 * Fintype.card S ∧
    (Forks.net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  exact GhostTransfer.Forks.count I

theorem fork_exact_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : ExactSupport I (Forks.net I) (Forks.image I) := by
  exact GhostTransfer.Forks.exact_support I

theorem fork_incomparable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (safe : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ (Forks.net I).above (Forks.image I (I.parent v)) (Forks.image I v) ∧
    ¬ (Forks.net I).above (Forks.image I v) (Forks.image I (I.parent v)) := by
  exact GhostTransfer.Forks.incomparable I safe h

theorem fork_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (safe : Safe I) :
    Dated I (Forks.net I) (Forks.image I) (geneTime I) (Forks.arrival I) ∧
      ∀ u v, Relation.TransGen (VEdge I) u v → Forks.image I u ≠ Forks.image I v := by
  exact GhostTransfer.Forks.dated I safe

theorem fork_construction {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (safe : Safe I) :
    (Forks.net I).Standard ∧ Dated I (Forks.net I) (Forks.image I) (geneTime I) (Forks.arrival I) ∧
      ExactSupport I (Forks.net I) (Forks.image I) ∧
      (∀ u v, Relation.TransGen (VEdge I) u v → Forks.image I u ≠ Forks.image I v) ∧
      (Forks.net I).hybrids.card = 2 * Fintype.card S ∧
      (Forks.net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  exact GhostTransfer.Forks.construction I hs safe

theorem possible_iff {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : Possible I ↔ Safe I := by
  exact GhostTransfer.possible_iff I hs

theorem core_exists {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : Nonempty (Core I) := by
  exact GhostTransfer.core_exists I

theorem support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Core I) (u : V) (s : S) : Support I u s ↔ signal I (A.front u) s := by
  exact GhostTransfer.Core.support A u s

theorem diverse_kept {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Core I) (d : Diverse I) {u : V} (hu : I.event u = .speciation) :
    Retain I A.front u := by
  exact GhostTransfer.Core.diverse_kept A d hu

theorem sketch_exists {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) : Nonempty (Sketch I) := by
  exact GhostTransfer.sketch_exists I hs

theorem regular {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (hs : 2 ≤ Fintype.card S) : A.host.Regular := by
  exact GhostTransfer.Sketch.regular A hs

theorem rank_bound {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) :
    A.host.hybrids.card ≤ (shared I).card ∧
    A.host.excess = (∑ s, (A.sources s).card) - Fintype.card S ∧
    A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  exact GhostTransfer.Sketch.rank_bound A

theorem ancestral {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    A.host.above (A.image u) (A.image v) ∧
    (A.image u = A.image v → ∃ e, A.image u = .inr e) := by
  exact GhostTransfer.Sketch.ancestral A d h

theorem exact_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) : ExactSupport I A.host A.image := by
  exact GhostTransfer.Sketch.exact_support A d

theorem separate {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) {u v : V} (h : ∀ s, ¬(Support I u s ∧ Support I v s)) :
    ¬ A.host.above (A.image u) (A.image v) := by
  exact GhostTransfer.Sketch.separate A h

theorem across {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) (a : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ A.host.above (A.image (I.parent v)) (A.image v) ∧
    ¬ A.host.above (A.image v) (A.image (I.parent v)) := by
  exact GhostTransfer.Sketch.across A d a h

theorem dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {I : Input V S} (A : Sketch I) (d : Diverse I) (a : Safe I) :
    Dated I A.host A.image (geneTime I) A.incoming := by
  exact GhostTransfer.Sketch.dated A d a

theorem simple_extension {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  exact GhostTransfer.simple_extension I hs h d

theorem two_species {W S : Type} [Fintype W] [Fintype S] (N : Host W S) (ok : N.Regular) {z : W} (m : z ∈ N.nodes)
    (b : 2 ≤ (N.nexts z).card) :
    ∃ s t, N.path z (N.tip s) ∧ N.path z (N.tip t) ∧ s ≠ t := by
  exact GhostTransfer.Host.two_species N ok m b

theorem need_diversity {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (h : Realizable I) : Diverse I := by
  exact GhostTransfer.need_diversity I h

theorem simple_iff {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) :
    Realizable I ↔ Safe I ∧ Diverse I := by
  exact GhostTransfer.simple_iff I hs

theorem observed_safe {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) : Safe I := by
  exact GhostTransfer.observed_safe I H

theorem observed_diverse {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) : Diverse I := by
  exact GhostTransfer.observed_diverse I H

theorem observed_simple {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : Observed I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  exact GhostTransfer.observed_simple I H

theorem cut_bound {W S : Type} [Fintype W] [Fintype S] (N : Host W S) (ok : N.Endpoints) (s : S) (T : Finset W)
    (disj : Disjoint T (N.sole s)) (sub : T ⊆ (N.sole s).biUnion N.prev) :
    T.card - 1 ≤ N.contribution s := by
  exact GhostTransfer.Host.cut_bound N ok s T disj sub

theorem force_sources {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]
    {I : Input V S} {N : Host W S} {μ : V → Locus W} (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    {s : S} {R : Finset V} (w : Witness I s R) : R.card - 1 ≤ N.contribution s := by
  exact GhostTransfer.force_sources d ok faith w

theorem lower_bound {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]
    {I : Input V S} {N : Host W S} {μ : V → Locus W} (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    (T : Finset S) (R : S → Finset V)
    (w : ∀ s ∈ T, Witness I s (R s)) (big : ∀ s ∈ T, 2 ≤ (R s).card) :
    T.card ≤ N.hybrids.card ∧ (∑ s ∈ T, ((R s).card - 1)) ≤ N.excess := by
  exact GhostTransfer.lower_bound d ok faith T R w big

theorem sharp_lower {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (d : Diverse I) (h : Saturated I) {W : Type} [Fintype W] (N : Host W S)
    (μ : V → Locus W)
    (ok : N.Endpoints) (faith : ExactSupport I N μ) :
    (shared I).card ≤ N.hybrids.card ∧ Fintype.card (Leaf I) - Fintype.card S ≤ N.excess := by
  exact GhostTransfer.sharp_lower I d h N μ ok faith

theorem optimal {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) (sat : Saturated I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = (shared I).card ∧
      A.host.excess = Fintype.card (Leaf I) - Fintype.card S ∧
      ∀ (W : Type) [Fintype W] (N : Host W S) (μ : V → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  exact GhostTransfer.optimal I hs h d sat

theorem grid_sharp {K : Type} [Fintype K] [DecidableEq K] (z : K) (h : 2 ≤ Fintype.card K) :
    let I := Grid.family z
    Observed I ∧ Saturated I ∧
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = 4 * Fintype.card K ∧
      A.host.excess = 4 * Fintype.card K * (Fintype.card K - 1) ∧
      ∀ (W : Type) [Fintype W] (N : Host W (Grid.Species K)) (μ : Grid.Gene K → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  exact GhostTransfer.grid_sharp z h

theorem reticulation_exact {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : (reticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  exact GhostTransfer.reticulation_exact I

theorem hybrid_bound {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : Fintype.card (Repeated I) ≤ Fintype.card S := by
  exact GhostTransfer.hybrid_bound I

theorem network_valid {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) : (NetworkValid I) := by
  exact GhostTransfer.network_valid I H

theorem graph_reticulation_exact {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) : (graphReticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  exact GhostTransfer.graph_reticulation_exact I

theorem internal_path {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u v : (Inner I)) (h : (Reach I) (.inner u) (.inner v)) :
    (VReach I) u.val v.val := by
  exact GhostTransfer.internal_path I u v h

theorem tip_reachable_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : (Inner I)) (s : S)
    (h : (Reach I) (.inner u) (.tip s)) : (Support I) u.val s := by
  exact GhostTransfer.tip_reachable_support I u s h

theorem original_to_place {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (v : V) : (PReach I) (.inr (.original v)) ((place I) v) := by
  exact GhostTransfer.original_to_place I v

theorem vertical_ancestry {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v := by
  exact GhostTransfer.vertical_ancestry I h

theorem ghost_support {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (u : V) (s : S) :
    (Reach I) ((phead I) ((place I) u)) (.tip s) ↔ Support I u s := by
  exact GhostTransfer.ghost_support I u s

theorem speciation_reconciliation {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) {u : V}
    (hu : I.event u = .speciation) :
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w)) := by
  exact GhostTransfer.speciation_reconciliation I H hu

theorem transfer_incomparable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) (v : (Transfer I)) :
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val)) := by
  exact GhostTransfer.transfer_incomparable I H v

theorem arc_dated {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (a : Arc I) : (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a) := by
  exact GhostTransfer.arc_dated I a

theorem event_inside {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : (Inside I) (.original v) ((geneTime I) v) := by
  exact GhostTransfer.event_inside I hv hs

theorem transfer_landing_overlap {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (v : (Transfer I)) :
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val)) := by
  exact GhostTransfer.transfer_landing_overlap I v

theorem reconciliation_valid {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) : (ReconciliationValid I) := by
  exact GhostTransfer.reconciliation_valid I H

theorem universal_extension {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (I : Input V S) (H : (Observed I)) :
    (NetworkValid I) ∧ (ReconciliationValid I) ∧
    Fintype.card (Repeated I) ≤ Fintype.card S ∧
    (graphReticulation I) = Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  exact GhostTransfer.universal_extension I H

end GhostTransferChallenge
