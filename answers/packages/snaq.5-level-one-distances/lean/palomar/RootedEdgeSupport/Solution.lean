module

public import RootedEdgeSupport

@[expose] public section

open RootedEdgeSupport RootedEdgeSupport.Net Classical

namespace RootedEdgeSupportChallenge

universe u v w z

theorem orientation_unique {V : Type u} {adjacent p q : V → V → Prop}
    {depth : V → ℕ}
    (hp : ∀ x y, p x y ↔ awayFromEntry adjacent depth x y)
    (hq : ∀ x y, q x y ↔ awayFromEntry adjacent depth x y) :
    p = q := by
  exact RootedEdgeSupport.orientation_unique hp hq

theorem rooted_metric {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P) :
    IsNatMetric (rootDistance M) := by
  exact RootedEdgeSupport.rooted_metric M

theorem rooting_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (same : M.project r = M.project s) :
    rootDistance M r s = 1 := by
  exact RootedEdgeSupport.rooting_distance_one M different same

theorem marked_move_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (step : M.graph.adjacent (M.mark r) (M.mark s)) :
    rootDistance M r s = 1 := by
  exact RootedEdgeSupport.marked_move_distance_one M different step

theorem projected_metric {R : Type u} {S : Type v} {P : Type w} [DecidableEq R] (M : MarkerModel R S P) :
    IsNatMetric (projectedDistance M) := by
  exact RootedEdgeSupport.projected_metric M

theorem projected_move_distance_one {R : Type u} {S : Type v} {P : Type w} [DecidableEq R]
    (M : MarkerModel R S P) {r s : R} (different : r ≠ s)
    (step : M.unmarkedGraph.adjacent (M.project r) (M.project s)) :
    projectedDistance M r s = 1 := by
  exact RootedEdgeSupport.projected_move_distance_one M different step

theorem caterpillar_nakhleh (n : ℕ) (hn : 4 ≤ n) :
    CrownTree.nakhlehNoDuplicates (CrownTree.terminalNNI n false)
      (CrownTree.terminalNNI n true) = n - 1 := by
  exact RootedEdgeSupport.caterpillar_nakhleh n hn

theorem cycle_key_symmetry {A : Type u} [DecidableEq A] (blocks : List (Finset A))
    (nonempty : blocks ≠ []) (hybrid : Option (Finset A)) (ends : Finset (Finset A))
    (i : ℕ) :
    cycleKey (blocks.rotate i) hybrid ends = cycleKey blocks hybrid ends ∧
      cycleKey blocks.reverse hybrid ends = cycleKey blocks hybrid ends := by
  exact RootedEdgeSupport.cycle_key_symmetry blocks nonempty hybrid ends i

theorem placement_keys_injective {V : Type u} {A : Type v} [DecidableEq A]
    (ring : V → List (Finset A)) (hybrid : V → Option (Finset A))
    (distinctBlobs : Function.Injective (fun v => (ring v).toFinset))
    (nonempty : ∀ v, ring v ≠ []) :
    Function.Injective (placementKey ring hybrid) := by
  exact RootedEdgeSupport.placement_keys_injective ring hybrid distinctBlobs nonempty

theorem matching_key_count {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (reference : Finset E) (sample : Finset F) (refKey : E → K) (sampleKey : F → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (injectiveSample : Set.InjOn sampleKey (↑sample : Set F)) :
    (∀ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs →
      pairs.card ≤ (keys reference refKey ∩ keys sample sampleKey).card) ∧
    (∃ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs ∧
      pairs.card = (keys reference refKey ∩ keys sample sampleKey).card) := by
  exact RootedEdgeSupport.matching_key_count reference sample refKey sampleKey injectiveRef injectiveSample

theorem edge_support_sum {E : Type u} {B : Type v} {K : Type w}
    [DecidableEq K] (reference : Finset E) (refKey : E → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (indices : Finset B) (weights : B → ℚ) (samples : B → Finset K)
    (nonneg : ∀ b ∈ indices, 0 ≤ weights b) (positive : 0 < ∑ b ∈ indices, weights b) :
    (∑ e ∈ reference, edgeSupport indices weights samples (refKey e)) =
      (∑ b ∈ indices, weights b * ((keys reference refKey ∩ samples b).card : ℚ)) /
        (∑ b ∈ indices, weights b) := by
  exact RootedEdgeSupport.edge_support_sum reference refKey injectiveRef indices weights samples nonneg positive

theorem align_once {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology G) (topology H) = alignment G H ∧
    ∃ p, residual (names p G) H = distance (topology G) (topology H) := by
  exact RootedEdgeSupport.Net.align_once G H

theorem topology_metric {A : Type u} [DecidableEq A] :
    IsNatMetric (distance (A := A)) := by
  exact RootedEdgeSupport.Net.topology_metric

theorem alignment_formula {A : Type u} [DecidableEq A] (G H : Graph A) :
    ∃ p : Renaming, (∀ q : Renaming,
      (names q G ∩ H).card ≤ (names p G ∩ H).card) ∧
        distance (topology G) (topology H) + (names p G ∩ H).card = max G.card H.card := by
  exact RootedEdgeSupport.Net.alignment_formula G H

theorem caterpillar_distinct (n : ℕ) (hn : 4 ≤ n) (side : Bool) :
    (CrownTree.terminalNNI n side).subtrees.Pairwise (fun x y => ¬CrownTree.Same x y) := by
  exact RootedEdgeSupport.caterpillar_distinct n hn side

theorem context_invariance {A : Type u} [DecidableEq A] (G : Graph A) (t : Token A)
    (p : Renaming) (r : ℕ) (s : Bool) :
    context r s (names p G) (token p t) = context r s G t := by
  exact RootedEdgeSupport.Net.context_invariance G t p r s

theorem orbit_criterion {A : Type u} [DecidableEq A] (L M : List (Finset A))
    (ne : L ≠ []) (nm : M ≠ []) :
    cycleOrbit L = cycleOrbit M ↔ List.IsRotated L M ∨ List.IsRotated L.reverse M := by
  exact RootedEdgeSupport.orbit_criterion L M ne nm

theorem agreement_invariance {A : Type u} [DecidableEq A] (G H : Graph A)
    (p q : Renaming) (r : ℕ) (s : Bool) :
    matched r s (names p G) (names q H) = matched r s G H := by
  exact RootedEdgeSupport.Net.agreement_invariance G H p q r s

theorem support_invariance {A : Type u} [DecidableEq A] {B : Type v} (G : Graph A)
    (S : B → Graph A) (I : Finset B) (w : B → ℚ) (p : Renaming) (q : B → Renaming)
    (r : ℕ) (s : Bool) (t : Token A) :
    support (names p G) (context r s (names p G)) I w (fun i => names (q i) (S i))
      (fun i => context r s (names (q i) (S i))) (token p t) =
      support G (context r s G) I w S (fun i => context r s (S i)) t := by
  exact RootedEdgeSupport.Net.support_invariance G S I w p q r s t

theorem matching_multiplicities {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) :
    (∀ P, goodMatching R S a b P → P.card ≤ overlap R S a b) ∧
    (∃ P, goodMatching R S a b P ∧ P.card = overlap R S a b) := by
  exact RootedEdgeSupport.matching_multiplicities R S a b

theorem orientation_recovery {V : Type u} {p q : V → V → Prop}
    (hp : forestData p) (hq : forestData q)
    (edges : forget p = forget q) (roots : entry p = entry q) : p = q := by
  exact RootedEdgeSupport.orientation_recovery hp hq edges roots

theorem edit_metric {V : Type u} (g : MoveGraph V) :
    IsNatMetric (editDistance g.adjacent) := by
  exact RootedEdgeSupport.edit_metric g

theorem lift_metric {R : Type u} {P : Type w} [DecidableEq R]
    (p : R → P) (d : P → P → ℕ) (metric : IsNatMetric d) :
    IsNatMetric (liftDistance p d) := by
  exact RootedEdgeSupport.lift_metric p d metric

theorem charge_test (budget edits k : ℕ) (h : 0 < budget) :
    charge budget edits ≤ k ↔ edits ≤ k * budget := by
  exact RootedEdgeSupport.charge_test budget edits k h

theorem charge_metric {S : Type v} (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) :
    IsNatMetric (capped d budget) := by
  exact RootedEdgeSupport.charge_metric d metric budget h

theorem uniform_response {R : Type u} {S : Type v} [DecidableEq R]
    (p : R → S) (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) (r s : R) (ne : r ≠ s) :
    liftDistance p (capped d budget) r s = 1 ↔ d (p r) (p s) ≤ budget := by
  exact RootedEdgeSupport.uniform_response p d metric budget h r s ne

theorem nni_projection {A : Type u} [DecidableEq A] (G : Graph A)
    (a b c : A) (u v : ℕ) (ab : b ≠ a) (bc : b ≠ c) (ac : a ≠ c) (uv : u ≠ v)
    (left : absent G b) (right : absent G c) :
    capped distance 2 (topology (triple G a b c u v)) (topology (triple G b a c u v)) = 1 := by
  exact RootedEdgeSupport.Net.nni_projection G a b c u v ab bc ac uv left right

theorem pack_valid {A : Type u} {E : Type v} [DecidableEq A] (S : Finset E)
    (f : E → Link A) : packed (pack S f) ∧ (pack S f).card = S.card := by
  exact RootedEdgeSupport.Net.pack_valid S f

theorem pack_overlap {A : Type u} {E : Type v} {F : Type w} [DecidableEq A]
    (S : Finset E) (T : Finset F) (f : E → Link A) (g : F → Link A) :
    (pack S f ∩ pack T g).card = overlap S T f g := by
  exact RootedEdgeSupport.Net.pack_overlap S T f g

theorem forgetting_contracts {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology (unsigned G)) (topology (unsigned H)) ≤
      distance (topology G) (topology H) := by
  exact RootedEdgeSupport.Net.forgetting_contracts G H

theorem shared_occurrences {A : Type u} [DecidableEq A] (G H : Graph A) (g : packed G)
    (h : packed H) :
    ∃ p : Renaming, (∀ q : Renaming, overlap (names q G) H Prod.fst Prod.fst ≤
      overlap (names p G) H Prod.fst Prod.fst) ∧
        distance (topology G) (topology H) + overlap (names p G) H Prod.fst Prod.fst =
          max G.card H.card := by
  exact RootedEdgeSupport.Net.shared_occurrences G H g h

theorem context_refines {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (l r : ℕ) (le : l ≤ r) (s : Bool) (eq : context r s G t = context r s H u) :
    context l s G t = context l s H u := by
  exact RootedEdgeSupport.Net.context_refines G H t u l r le s eq

theorem context_complete {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (r : ℕ) (g : ∀ x ∈ G, inside G t.1 r x.1) (h : ∀ y ∈ H, inside H u.1 r y.1) :
    context r false G t = context r false H u ↔
      ∃ p : Renaming, names p G = H ∧ rename p t.1 = u.1 := by
  exact RootedEdgeSupport.Net.context_complete G H t u r g h

theorem topology_criterion {A : Type u} [DecidableEq A] (G H : Graph A) :
    topology G = topology H ↔ ∃ p : Renaming, names p G = H := by
  exact RootedEdgeSupport.Net.topology_criterion G H

theorem preserve_slots {A : Type u} [DecidableEq A] (G : Graph A) (p : Renaming) :
    packed (names p G) ↔ packed G := by
  exact RootedEdgeSupport.Net.preserve_slots G p

theorem graph_root_metric {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) :
    IsNatMetric (liftDistance P (capped distance b)) := by
  exact RootedEdgeSupport.Net.graph_root_metric P b pos

theorem edit_criterion {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) (r s : R) (ne : r ≠ s)
    (G H : Graph A) (g : P r = topology G) (h : P s = topology H) :
    liftDistance P (capped distance b) r s = 1 ↔
    ∃ p : Renaming, (names p G \ H).card ≤ b ∧ (H \ names p G).card ≤ b := by
  exact RootedEdgeSupport.Net.edit_criterion P b pos r s ne G H g h

theorem two_replacements {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (r s : R) (ne : r ≠ s)
    (G : Graph A) (a b c d : Token A)
    (g : P r = topology (G ∪ {a,b})) (h : P s = topology (G ∪ {c,d})) :
    liftDistance P (capped distance 2) r s = 1 := by
  exact RootedEdgeSupport.Net.two_replacements P r s ne G a b c d g h

theorem radius_exists {A : Type u} [DecidableEq A] (G : Graph A) (h : connected G) :
    ∃ r, covers G r := by
  exact RootedEdgeSupport.Net.radius_exists G h

theorem full_match {A : Type u} [DecidableEq A] (G H : Graph A) (r : ℕ)
    (ne : G.Nonempty) (g : covers G r) (h : covers H r) :
    (∃ t ∈ G, ∃ u ∈ H, context r false G t = context r false H u) ↔
      topology G = topology H := by
  exact RootedEdgeSupport.Net.full_match G H r ne g h

theorem matching_order {A : Type u} [DecidableEq A] (G H : Graph A) (l r : ℕ)
    (le : l ≤ r) (s : Bool) : matched r s G H ≤ matched l s G H := by
  exact RootedEdgeSupport.Net.matching_order G H l r le s

theorem share_characterization {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K)
    (f : E → ℚ) (k : K) (hk : k ∈ keys R a)
    (same : ∀ e ∈ copies R a k, ∀ e' ∈ copies R a k, f e = f e') :
    (∑ e ∈ copies R a k, f e) = (min (copies R a k).card (copies S b k).card : ℕ) ↔
      ∀ e ∈ copies R a k, f e = share R S a b e := by
  exact RootedEdgeSupport.share_characterization R S a b f k hk same

theorem support_multiplicities {E : Type u} {F : Type v} {K : Type w} {B : Type z}
    [DecidableEq K] (R : Finset E) (a : E → K) (I : Finset B) (w : B → ℚ)
    (S : B → Finset F) (b : B → F → K)
    (nonneg : ∀ i ∈ I, 0 ≤ w i) (positive : 0 < ∑ i ∈ I, w i) :
    (∀ e, 0 ≤ support R a I w S b e ∧ support R a I w S b e ≤ 1) ∧
      (∑ e ∈ R, support R a I w S b e) =
      (∑ i ∈ I, w i * (overlap R (S i) a (b i) : ℚ)) / (∑ i ∈ I, w i) := by
  exact RootedEdgeSupport.support_multiplicities R a I w S b nonneg positive

end RootedEdgeSupportChallenge
