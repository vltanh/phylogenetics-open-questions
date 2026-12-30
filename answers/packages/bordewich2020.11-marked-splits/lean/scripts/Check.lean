import MarkedSplits.Solution

set_option autoImplicit false

namespace MarkedSplits

open Finset
open scoped Classical

example (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    (insertMarker G p c u z).vertices.card = G.vertices.card + 2 ∧
    (insertMarker G p c u z).arcs.card = G.arcs.card + 2 := by
  exact MarkedSplits.marker_size G p c u z arc endpoints hu hz huz

example (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    rank (insertMarker G p c u z) = rank G := by
  exact MarkedSplits.marker_rank G p c u z arc endpoints hu hz huz

example (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z)
    (h : V → ℕ) (htop : ∀ e ∈ G.arcs, h e.1 < h e.2) :
    ∃ h' : V → ℕ, ∀ e ∈ (insertMarker G p c u z).arcs, h' e.1 < h' e.2 := by
  exact MarkedSplits.marker_acyclic G p c u z arc endpoints hu hz huz h htop

example (A : Finset Arc) (p c u a b : V)
    (h : reaches A a b) : reaches (splitArc A p c u) a b := by
  exact MarkedSplits.split_arc_preserves_path A p c u a b h

example (A : Finset Arc) (p c u z a b : V)
    (h : reaches A a b) : reaches (extendImage A p c u z) a b := by
  exact MarkedSplits.old_path_in_marked_image A p c u z a b h

example (A : Finset Arc) (p c u z a : V)
    (h : reaches A a p) : reaches (extendImage A p c u z) a z := by
  exact MarkedSplits.new_marker_reachable A p c u z a h

example (A : Finset Arc) (p c u z : V) (h : (p,c) ∈ A)
    (hcz : c ≠ z) : 2 ≤ (post (extendImage A p c u z) u).card := by
  exact MarkedSplits.colour_branches_at_marker A p c u z h hcz

example (A : Finset Arc) (p c d u z : V)
    (old : (p,d) ∈ A) (hcd : d ≠ c) (hdu : d ≠ u) :
    2 ≤ (post (extendImage A p c u z) p).card := by
  exact MarkedSplits.colour_branches_at_original_split A p c d u z old hcd hdu

example (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    rank G = ∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1) := by
  exact MarkedSplits.rank_indegree_excess G hr htarget hzero hp

example (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    (G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card).card ≤ rank G := by
  exact MarkedSplits.reticulations_bounded_by_rank G hr htarget hzero hp

example (distinguished other edges distinguishedDegree : ℕ)
    (tree : edges + 1 = distinguished + other)
    (degreeSum : 2*edges = distinguishedDegree + 3*other)
    (positiveDegree : distinguished ≤ distinguishedDegree) :
    edges + 3 ≤ 2*distinguished := by
  exact MarkedSplits.contracted_tree_edge_bound distinguished other edges distinguishedDegree tree degreeSum positiveDegree

example (edges : Finset Arc) (distinguished : ℕ)
    (cap : edges.card ≤ 2*distinguished) :
    edges.powerset.card ≤ 2 ^ (2*distinguished) := by
  exact MarkedSplits.forest_cut_budget edges distinguished cap

example (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) : (extensions predecessor w fuel pts).card ≤ (max 1 w)^fuel := by
  exact MarkedSplits.width_enumeration_bound predecessor w fuel pts

example (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) (order : List V) (h : AvailableOrder predecessor w pts order)
    (hlen : order.length ≤ fuel) : order ∈ extensions predecessor w fuel pts := by
  exact MarkedSplits.available_order_enumerated predecessor w fuel pts order h hlen

example (H : Coloured) (w : ℕ) (i : Fin 4) (pts : Finset V)
    (hs : pts ⊆ hidden H) (hw : WidthLE H w) :
    (frontier (fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)) pts).card ≤ w := by
  exact MarkedSplits.width_bounds_frontier H w i pts hs hw

example (H : Coloured) (v a b : V) (i : Fin 4)
    (ha : ∀ j, (v,a) ∈ H.paths j) (hb : (v,b) ∈ H.paths i) (hab : a ≠ b) :
    v ∉ hidden H := by
  exact MarkedSplits.shared_arc_excludes_hidden H v a b i ha hb hab

example {P : Profile} {H : Coloured} (hc : compact P H)
    (S : Finset V) (i : Fin 4) (hsub : S ⊆ H.G.vertices)
    (hmiss : ∀ v ∈ S, (post H.G.arcs v).card = 2 ∧ (post (H.paths i) v).card < 2) :
    S.card ≤ rank H.G := by
  exact MarkedSplits.missing_forks_bound hc S i hsub hmiss

example {P : Profile} {H : Coloured} (hc : compact P H) :
    (hidden H).card ≤ rank H.G := by
  exact MarkedSplits.hidden_bound hc

example {P : Profile} {H : Coloured} (_hp : good P) (hc : compact P H) :
    (hidden H).card ≤ 2 * rank H.G := by
  exact MarkedSplits.hidden_cap _hp hc

example {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    (serial H i).card ≤ rank H.G := by
  exact MarkedSplits.serial_bound hc i

example {P : Profile} {H : Coloured} (hc : compact P H)
    (hn : P.taxa.Nonempty) (i : Fin 4) :
    (forks H.G (H.paths i)).card + 1 = P.taxa.card := by
  exact MarkedSplits.fork_count hc hn i

example {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    Set.InjOn (desc (H.paths i) P.taxa) (forks H.G (H.paths i)) := by
  exact MarkedSplits.fork_injective hc i

example {P : Profile} {H : Coloured} (hc : compact P H) (hn : 2 ≤ P.taxa.card) :
    good P := by
  exact MarkedSplits.compact.good hc hn

example {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (hc : compact P H) (hv : v ∈ hidden H) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  exact MarkedSplits.hidden_off_hull i hc hv hC

example {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (_hp : good P) (hc : compact P H) (hv : v ∈ hidden H)
    (_hi : (post (H.paths i) v).Nonempty) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  exact MarkedSplits.outside_hull i _hp hc hv _hi hC

example {P : Profile} {H : Coloured} (hc : compact P H) :
    (deletionForest H P.taxa).card ≤ rank H.G + 1 := by
  exact MarkedSplits.deletion_bound hc

example {P : Profile} {H : Coloured} {a b : V}
    (hc : compact P H) (ha : a ∈ labels P.taxa) (hb : b ∈ labels P.taxa) :
    undirected (kept H.G) (labelVertex H.G a) (labelVertex H.G b) ↔
      sameSide (cuts H P.taxa) a b := by
  exact MarkedSplits.cut_characterization hc ha hb

example (F : Forest) (R : Finset V) (h : laminar F) :
    (project F R).card ≤ 2*R.card + 1 := by
  exact MarkedSplits.projection_bound F R h

example (P Q : Profile) (F : Forest) (hq : good Q) :
    (candidates P Q F).card ≤ 2 ^ (2*(F.card+(Q.taxa \ P.taxa).card)+1) := by
  exact MarkedSplits.candidates_bound P Q F hq

example {P Q : Profile} {J : Coloured} {F : Forest}
    (hc : compact Q J) (hf : restrictForest (deletionForest J Q.taxa) P.taxa = F) :
    reconstruct Q.taxa F (project (cuts J Q.taxa) (reps P Q F)) = deletionForest J Q.taxa := by
  exact MarkedSplits.recover_forest hc hf

example {P Q : Profile} {J : Coloured} {F : Forest}
    (hc : compact Q J) (hf : restrictForest (deletionForest J Q.taxa) P.taxa = F) :
    deletionForest J Q.taxa ∈ candidates P Q F := by
  exact MarkedSplits.augmented_complete hc hf

example :
    ∃ c : ℕ, ∀ (P Q : Profile) (F : Forest) (k j : ℕ), good P → good Q →
    P.taxa ⊆ Q.taxa → (Q.taxa \ P.taxa).card = j → F.card ≤ k+1 →
    ∃ L : Finset Forest, L.card ≤ 2^(c*(k+j+1)) ∧
      ∀ J, compact Q J → agrees P Q J → rank J.G ≤ k →
        restrictForest (deletionForest J Q.taxa) P.taxa = F → deletionForest J Q.taxa ∈ L := by
  exact MarkedSplits.augmented_forest_list

example {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    ∃ A, H.paths i ⊆ A ∧ spanning H.G A := by
  exact MarkedSplits.image_extension hc i

example {G : Graph} {p c u z : V} {A : Finset Arc}
    (h : Fresh G p c u z) (ha : spanning G A) :
    spanning (insertMarker G p c u z) (extendImage A p c u z) := by
  exact MarkedSplits.lift_spanning h ha

example {P : Profile} {H : Coloured} {i : Fin 4} {A : Finset Arc}
    {p c u : V} {n : ℕ} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (hs : H.paths i ⊆ A) (ha : spanning H.G A) :
    clades (insertMarker H.G p c u (.inl n))
      (live (extendImage A p c u (.inl n)) (insert n P.taxa)) P.taxa = P.rows i := by
  exact MarkedSplits.old_clades hc h hs ha

example {P : Profile} {H J : Coloured} {p c u z : V} {Y : Finset ℕ}
    (hc : compact P H) (h : Fresh H.G p c u z)
    (hG : J.G = insertMarker H.G p c u z) (hx : P.taxa ⊆ Y) :
    restrictForest (deletionForest J Y) P.taxa = deletionForest H P.taxa := by
  exact MarkedSplits.insert_forest hc h hG hx

example {P : Profile} {H : Coloured} {p c u : V} {n : ℕ}
    {T : Fin 4 → Finset Arc} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (ht : ∀ i, H.paths i ⊆ T i ∧ spanning H.G (T i)) :
    let J := markerStep H P.taxa p c u n T
    compact (recording (insert n P.taxa) J) J := by
  exact MarkedSplits.step_compact hc h ht

example {P : Profile} {H : Coloured} {p c u : V} {n : ℕ}
    {T : Fin 4 → Finset Arc} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (hp : (post H.G.arcs p).card = 2) (ht : ∀ i, H.paths i ⊆ T i) :
    hidden (markerStep H P.taxa p c u n T) ⊆ (hidden H).erase p := by
  exact MarkedSplits.step_hidden hc h hp ht

example {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H)
    (j : ℕ) (hj : (hidden H).card ≤ j) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = j ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  exact MarkedSplits.mark_budget hp hc j hj

example {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = (hidden H).card ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  exact MarkedSplits.mark_invisible hp hc

example {T : Tips} (h : CherryFree T) :
    (∀ x y z, nextTaxon T x z → nextTaxon T y z → x = y) ∧
    (∀ x y z, nextTaxon T x y → nextTaxon T x z → y = z) ∧
    (∃ t : ℕ → ℕ, ∀ x y, nextTaxon T x y → t x < t y) := by
  exact MarkedSplits.strict_chain_paths h

example {T : Tips} (h : CherryFree T) {x y : ℕ}
    (hx : onChain T x) (hy : onChain T y) (i : Fin 4) (he : T.p i x = T.p i y) : x = y := by
  exact MarkedSplits.disjoint_parents h hx hy i he

example (k internal edgeRetic leafRetic edges : ℕ)
    (hr : k = edgeRetic + leafRetic)
    (hi : edges = internal + 2*k)
    (ho : edges = 1 + 2*internal + edgeRetic) :
    edges + leafRetic + 1 ≤ 5*k := by
  exact MarkedSplits.generator_sides k internal edgeRetic leafRetic edges hr hi ho

example {D : SideData} {R : Finset ℕ} {k : ℕ}
    (h : SideRules D) (hr : removal D R) (hs : D.sides.card + 1 ≤ 5*k) :
    (D.X.image D.group).card + 2 ≤ 10*k ∧ R.card + 2 ≤ 10*k := by
  exact MarkedSplits.anchor_reduction_size h hr hs

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    {i j : Fin 4} {w v : V} (hs : Coherent P H s π)
    (he : s i w = s j w) (hp : undirected (H.paths i ∩ H.paths j) w v) :
    s i v = s j v := by
  exact MarkedSplits.shared_propagation hs he hp

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V} {v : V}
    (hc : compact P H) (hs : Coherent P H s π) (hv : v ∈ H.G.vertices)
    (hbad : (pre H.G.arcs v).card + (copies H s v).card < (incoming H s π v).card + 1) :
    v ∈ conflicts H ∧ (copies H s v).card = 2 ∧
      (incoming H s π v).card = 4 ∧ ¬ protectedArm H s v := by
  exact MarkedSplits.local_crossing hc hs hv hbad

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) :
    rank (splitGraph H s).G ≤ rank H.G + (exposed H s).card := by
  exact MarkedSplits.splitting_defect hc hs

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) (hh : covered H s) :
    rank (splitGraph H s).G ≤ rank H.G := by
  exact MarkedSplits.splitting_rank hc hs hh

example {P : Profile} {H : Coloured} (hc : compact P H) :
    (conflicts H).card ≤ rank H.G := by
  exact MarkedSplits.conflict_cap hc

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) : shape P (splitGraph H s) := by
  exact MarkedSplits.splitting_display hc hs

example {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) (hh : covered H s) :
    shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G := by
  exact MarkedSplits.crossing_reconstruction hc hs hh

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    {a b : Slot} (h : Accurate P H D L) (hab : Joined D a b) :
    actual L a = actual L b := by
  exact MarkedSplits.closure_sound h hab

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (h : Accurate P H D L) :
    ∃ s π, realization D L s ∧ Coherent P H s π := by
  exact MarkedSplits.closure_partition h

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (h : Faithful P H D L) :
    ∃ s π, realization D L s ∧ Coherent P H s π ∧ covered H s := by
  exact MarkedSplits.realize_slots h

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G + (unresolved H D L).card := by
  exact MarkedSplits.port_defect hc h

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Faithful P H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G := by
  exact MarkedSplits.port_reconstruction hc h

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (S : Finset (Slot × Slot))
    (h : ∀ a b, (a,b) ∈ S → actual L a = actual L b) :
    ∃ D, Accurate P H D L ∧ D.seeds = S ∪ compulsory P H.G L := by
  exact MarkedSplits.accurate_code hc L S h

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (S : Finset (Slot × Slot))
    (h : ∀ a b, (a,b) ∈ S → actual L a = actual L b)
    (cover : ∀ v ∈ conflicts H, ∃ p i j w, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧
      (slot L i w,slot L j w) ∈ S ∪ compulsory P H.G L ∧ undirected (H.paths i ∩ H.paths j) w v) :
    ∃ D, Faithful P H D L ∧ clues P H.G D L ⊆ S := by
  exact MarkedSplits.instructions_of_cover hc L S h cover

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D, Faithful P H D L ∧ (clues P H.G D L).card ≤ rank H.G := by
  exact MarkedSplits.seed_budget hc L

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D s, Faithful P H D L ∧ (clues P H.G D L).card ≤ rank H.G ∧ realization D L s ∧
      shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G := by
  exact MarkedSplits.coded_witness hc L

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (R : Finset V) (hR : R ⊆ conflicts H) :
    ∃ D s, Accurate P H D L ∧ (clues P H.G D L).card ≤ R.card ∧ realization D L s ∧
      shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G + ((conflicts H).card - R.card) := by
  exact MarkedSplits.partial_code hc L R hR

example (X Y : Finset V) (f : X ≃ Y) :
    X.attach.image (fun x => (x.val,(f x).val)) ∈ pairings X Y ∧
      (pairings X Y).card ≤ X.card.factorial := by
  exact MarkedSplits.pairing_budget X Y f

example (A B : Finset Arc) (X Y : Finset V) (w : ℕ) :
    (widthPairings A B X Y w).card ≤ (max 1 w)^(X.card+Y.card) := by
  exact MarkedSplits.width_pairing_budget A B X Y w

example {P : Profile} {H : Coloured} (hc : compact P H) (S : Finset V) :
    ∃ l : List V, l.toFinset = S ∧ l.length = S.card ∧
      ∀ (f : V ≃ V) (A : Finset Arc) (w : ℕ),
      (∀ a b, reaches A (f a) (f b) → reaches H.G.arcs a b) →
      width A (S.image f) w → l.map f ∈ schedules A (S.image f) w := by
  exact MarkedSplits.global_schedule hc S

example {P : Profile} {H : Coloured}
    {i j : Fin 4} (hc : compact P H) (L : Position) (S : Finset V) (w : ℕ)
    (hi : width (wires H (fun a => L a) i) (S.image (L i)) w)
    (hj : width (wires H (fun a => L a) j) (S.image (L j)) w) :
    S.image (fun x => (L i x,L j x)) ∈ widthPairings
      (wires H (fun a => L a) i) (wires H (fun a => L a) j)
      (S.image (L i)) (S.image (L j)) w := by
  exact MarkedSplits.width_pairing_complete hc L S w hi hj

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∀ v ∈ H.G.vertices, identified H D L v := by
  exact MarkedSplits.reverse_identification hc h hb

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D, Accurate P H D L ∧ bridged H D L ∧ (clues P H.G D L).card ≤ (hidden H).card := by
  exact MarkedSplits.bridge_budget hc L

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G ∧ ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  exact MarkedSplits.bridge_reconstruction hc h hb

example {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G = rank H.G ∧ ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  exact MarkedSplits.exact_bridge_rank hc h hb

example {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (hh : hidden H = ∅) :
    ∃ D s, D.seeds = compulsory P H.G L ∧ Accurate P H D L ∧ realization D L s ∧
      shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G ∧
      ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  exact MarkedSplits.tight_empty_code hc L hh

end MarkedSplits
