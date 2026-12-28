module

public import RootedEdgeSupport.Statements

@[expose] public section

open RootedEdgeSupport RootedEdgeSupport.Net Classical

namespace RootedEdgeSupportChallenge

universe u v w z

theorem orientation_unique {V : Type u} {adjacent p q : V → V → Prop}
    {depth : V → ℕ}
    (hp : ∀ x y, p x y ↔ awayFromEntry adjacent depth x y)
    (hq : ∀ x y, q x y ↔ awayFromEntry adjacent depth x y) :
    p = q := by
  sorry

theorem rooted_metric {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P) :
    IsNatMetric (rootDistance M) := by
  sorry

theorem rooting_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (same : M.project r = M.project s) :
    rootDistance M r s = 1 := by
  sorry

theorem marked_move_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (step : M.graph.adjacent (M.mark r) (M.mark s)) :
    rootDistance M r s = 1 := by
  sorry

theorem projected_metric {R : Type u} {S : Type v} {P : Type w} [DecidableEq R] (M : MarkerModel R S P) :
    IsNatMetric (projectedDistance M) := by
  sorry

theorem projected_move_distance_one {R : Type u} {S : Type v} {P : Type w} [DecidableEq R]
    (M : MarkerModel R S P) {r s : R} (different : r ≠ s)
    (step : M.unmarkedGraph.adjacent (M.project r) (M.project s)) :
    projectedDistance M r s = 1 := by
  sorry

theorem caterpillar_nakhleh (n : ℕ) (hn : 4 ≤ n) :
    CrownTree.nakhlehNoDuplicates (CrownTree.terminalNNI n false)
      (CrownTree.terminalNNI n true) = n - 1 := by
  sorry

theorem cycle_key_symmetry {A : Type u} [DecidableEq A] (blocks : List (Finset A))
    (nonempty : blocks ≠ []) (hybrid : Option (Finset A)) (ends : Finset (Finset A))
    (i : ℕ) :
    cycleKey (blocks.rotate i) hybrid ends = cycleKey blocks hybrid ends ∧
      cycleKey blocks.reverse hybrid ends = cycleKey blocks hybrid ends := by
  sorry

theorem placement_keys_injective {V : Type u} {A : Type v} [DecidableEq A]
    (ring : V → List (Finset A)) (hybrid : V → Option (Finset A))
    (distinctBlobs : Function.Injective (fun v => (ring v).toFinset))
    (nonempty : ∀ v, ring v ≠ []) :
    Function.Injective (placementKey ring hybrid) := by
  sorry

theorem matching_key_count {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (reference : Finset E) (sample : Finset F) (refKey : E → K) (sampleKey : F → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (injectiveSample : Set.InjOn sampleKey (↑sample : Set F)) :
    (∀ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs →
      pairs.card ≤ (keys reference refKey ∩ keys sample sampleKey).card) ∧
    (∃ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs ∧
      pairs.card = (keys reference refKey ∩ keys sample sampleKey).card) := by
  sorry

theorem edge_support_sum {E : Type u} {B : Type v} {K : Type w}
    [DecidableEq K] (reference : Finset E) (refKey : E → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (indices : Finset B) (weights : B → ℚ) (samples : B → Finset K)
    (nonneg : ∀ b ∈ indices, 0 ≤ weights b) (positive : 0 < ∑ b ∈ indices, weights b) :
    (∑ e ∈ reference, edgeSupport indices weights samples (refKey e)) =
      (∑ b ∈ indices, weights b * ((keys reference refKey ∩ samples b).card : ℚ)) /
        (∑ b ∈ indices, weights b) := by
  sorry

theorem align_once {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology G) (topology H) = alignment G H ∧
    ∃ p, residual (names p G) H = distance (topology G) (topology H) := by
  sorry

theorem topology_metric {A : Type u} [DecidableEq A] :
    IsNatMetric (distance (A := A)) := by
  sorry

theorem alignment_formula {A : Type u} [DecidableEq A] (G H : Graph A) :
    ∃ p : Renaming, (∀ q : Renaming,
      (names q G ∩ H).card ≤ (names p G ∩ H).card) ∧
        distance (topology G) (topology H) + (names p G ∩ H).card = max G.card H.card := by
  sorry

theorem caterpillar_distinct (n : ℕ) (hn : 4 ≤ n) (side : Bool) :
    (CrownTree.terminalNNI n side).subtrees.Pairwise (fun x y => ¬CrownTree.Same x y) := by
  sorry

theorem context_invariance {A : Type u} [DecidableEq A] (G : Graph A) (t : Token A)
    (p : Renaming) (r : ℕ) (s : Bool) :
    context r s (names p G) (token p t) = context r s G t := by
  sorry

theorem orbit_criterion {A : Type u} [DecidableEq A] (L M : List (Finset A))
    (ne : L ≠ []) (nm : M ≠ []) :
    cycleOrbit L = cycleOrbit M ↔ List.IsRotated L M ∨ List.IsRotated L.reverse M := by
  sorry

theorem agreement_invariance {A : Type u} [DecidableEq A] (G H : Graph A)
    (p q : Renaming) (r : ℕ) (s : Bool) :
    matched r s (names p G) (names q H) = matched r s G H := by
  sorry

theorem support_invariance {A : Type u} [DecidableEq A] {B : Type v} (G : Graph A)
    (S : B → Graph A) (I : Finset B) (w : B → ℚ) (p : Renaming) (q : B → Renaming)
    (r : ℕ) (s : Bool) (t : Token A) :
    support (names p G) (context r s (names p G)) I w (fun i => names (q i) (S i))
      (fun i => context r s (names (q i) (S i))) (token p t) =
      support G (context r s G) I w S (fun i => context r s (S i)) t := by
  sorry

theorem matching_multiplicities {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) :
    (∀ P, goodMatching R S a b P → P.card ≤ overlap R S a b) ∧
    (∃ P, goodMatching R S a b P ∧ P.card = overlap R S a b) := by
  sorry

theorem orientation_recovery {V : Type u} {p q : V → V → Prop}
    (hp : forestData p) (hq : forestData q)
    (edges : forget p = forget q) (roots : entry p = entry q) : p = q := by
  sorry

theorem edit_metric {V : Type u} (g : MoveGraph V) :
    IsNatMetric (editDistance g.adjacent) := by
  sorry

theorem lift_metric {R : Type u} {P : Type w} [DecidableEq R]
    (p : R → P) (d : P → P → ℕ) (metric : IsNatMetric d) :
    IsNatMetric (liftDistance p d) := by
  sorry

theorem charge_test (budget edits k : ℕ) (h : 0 < budget) :
    charge budget edits ≤ k ↔ edits ≤ k * budget := by
  sorry

theorem charge_metric {S : Type v} (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) :
    IsNatMetric (capped d budget) := by
  sorry

theorem uniform_response {R : Type u} {S : Type v} [DecidableEq R]
    (p : R → S) (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) (r s : R) (ne : r ≠ s) :
    liftDistance p (capped d budget) r s = 1 ↔ d (p r) (p s) ≤ budget := by
  sorry

theorem nni_projection {A : Type u} [DecidableEq A] (G : Graph A)
    (a b c : A) (u v : ℕ) (ab : b ≠ a) (bc : b ≠ c) (ac : a ≠ c) (uv : u ≠ v)
    (left : absent G b) (right : absent G c) :
    capped distance 2 (topology (triple G a b c u v)) (topology (triple G b a c u v)) = 1 := by
  sorry

theorem pack_valid {A : Type u} {E : Type v} [DecidableEq A] (S : Finset E)
    (f : E → Link A) : packed (pack S f) ∧ (pack S f).card = S.card := by
  sorry

theorem pack_overlap {A : Type u} {E : Type v} {F : Type w} [DecidableEq A]
    (S : Finset E) (T : Finset F) (f : E → Link A) (g : F → Link A) :
    (pack S f ∩ pack T g).card = overlap S T f g := by
  sorry

theorem forgetting_contracts {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology (unsigned G)) (topology (unsigned H)) ≤
      distance (topology G) (topology H) := by
  sorry

theorem shared_occurrences {A : Type u} [DecidableEq A] (G H : Graph A) (g : packed G)
    (h : packed H) :
    ∃ p : Renaming, (∀ q : Renaming, overlap (names q G) H Prod.fst Prod.fst ≤
      overlap (names p G) H Prod.fst Prod.fst) ∧
        distance (topology G) (topology H) + overlap (names p G) H Prod.fst Prod.fst =
          max G.card H.card := by
  sorry

theorem context_refines {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (l r : ℕ) (le : l ≤ r) (s : Bool) (eq : context r s G t = context r s H u) :
    context l s G t = context l s H u := by
  sorry

theorem context_complete {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (r : ℕ) (g : ∀ x ∈ G, inside G t.1 r x.1) (h : ∀ y ∈ H, inside H u.1 r y.1) :
    context r false G t = context r false H u ↔
      ∃ p : Renaming, names p G = H ∧ rename p t.1 = u.1 := by
  sorry

theorem topology_criterion {A : Type u} [DecidableEq A] (G H : Graph A) :
    topology G = topology H ↔ ∃ p : Renaming, names p G = H := by
  sorry

theorem preserve_slots {A : Type u} [DecidableEq A] (G : Graph A) (p : Renaming) :
    packed (names p G) ↔ packed G := by
  sorry

theorem graph_root_metric {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) :
    IsNatMetric (liftDistance P (capped distance b)) := by
  sorry

theorem edit_criterion {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) (r s : R) (ne : r ≠ s)
    (G H : Graph A) (g : P r = topology G) (h : P s = topology H) :
    liftDistance P (capped distance b) r s = 1 ↔
    ∃ p : Renaming, (names p G \ H).card ≤ b ∧ (H \ names p G).card ≤ b := by
  sorry

theorem two_replacements {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (r s : R) (ne : r ≠ s)
    (G : Graph A) (a b c d : Token A)
    (g : P r = topology (G ∪ {a,b})) (h : P s = topology (G ∪ {c,d})) :
    liftDistance P (capped distance 2) r s = 1 := by
  sorry

theorem radius_exists {A : Type u} [DecidableEq A] (G : Graph A) (h : connected G) :
    ∃ r, covers G r := by
  sorry

theorem full_match {A : Type u} [DecidableEq A] (G H : Graph A) (r : ℕ)
    (ne : G.Nonempty) (g : covers G r) (h : covers H r) :
    (∃ t ∈ G, ∃ u ∈ H, context r false G t = context r false H u) ↔
      topology G = topology H := by
  sorry

theorem matching_order {A : Type u} [DecidableEq A] (G H : Graph A) (l r : ℕ)
    (le : l ≤ r) (s : Bool) : matched r s G H ≤ matched l s G H := by
  sorry

theorem share_characterization {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K)
    (f : E → ℚ) (k : K) (hk : k ∈ keys R a)
    (same : ∀ e ∈ copies R a k, ∀ e' ∈ copies R a k, f e = f e') :
    (∑ e ∈ copies R a k, f e) = (min (copies R a k).card (copies S b k).card : ℕ) ↔
      ∀ e ∈ copies R a k, f e = share R S a b e := by
  sorry

theorem support_multiplicities {E : Type u} {F : Type v} {K : Type w} {B : Type z}
    [DecidableEq K] (R : Finset E) (a : E → K) (I : Finset B) (w : B → ℚ)
    (S : B → Finset F) (b : B → F → K)
    (nonneg : ∀ i ∈ I, 0 ≤ w i) (positive : 0 < ∑ i ∈ I, w i) :
    (∀ e, 0 ≤ support R a I w S b e ∧ support R a I w S b e ≤ 1) ∧
      (∑ e ∈ R, support R a I w S b e) =
      (∑ i ∈ I, w i * (overlap R (S i) a (b i) : ℚ)) / (∑ i ∈ I, w i) := by
  sorry

end RootedEdgeSupportChallenge
