module

public import GalledMinors.WitnessDefs
public import GalledMinors.WidthDefs
public import GalledMinors.CutDefs
public import GalledMinors.FanDefs

@[expose] public section
namespace GalledMinorsChallenge
open GalledMinors GalledMinors.Vertex

theorem hit_splice {V : Type} (l r : Bags V) (b c : Finset V) (P : Finset V → Prop) :
    hit (.splice l r b c) P ↔ hit l P ∨ hit r P := by
  sorry

theorem overlap_parts {V : Type} (l r : Bags V) (b c : Finset V)
    (hl : linked (.splice l r b c)) (P Q : Finset V → Prop)
    (hp : runs (.splice l r b c) P) (hq : runs (.splice l r b c) Q)
    (ho : hit (.splice l r b c) (fun x => P x ∧ Q x)) :
    (hit l P → hit l Q → hit l (fun x => P x ∧ Q x)) ∧
    (hit r P → hit r Q → hit r (fun x => P x ∧ Q x)) := by
  sorry

theorem runs_union {V : Type} (t : Bags V) (h : linked t) (P Q : Finset V → Prop)
    (hp : runs t P) (hq : runs t Q)
    (ho : hit t P → hit t Q → hit t (fun x => P x ∧ Q x)) :
    runs t (fun x => P x ∨ Q x) := by
  sorry

theorem runs_of_pairs {V : Type} (t : Bags V) (P : Finset V → Prop)
    (h : ∀ b c, occurs t b → occurs t c → P b → P c →
      ∃ Q, runs t Q ∧ Q b ∧ Q c ∧ ∀ z, Q z → P z) : runs t P := by
  sorry

theorem bag_helly {V I : Type} (t : Bags V) (h : linked t) (P : I → Finset V → Prop)
    (hc : ∀ i, runs t (P i)) (ho : ∀ i j, hit t (fun x => P i x ∧ P j x)) :
    ∃ b, occurs t b ∧ ∀ i, P i b := by
  sorry

theorem path_predicate {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (x y : V) (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x y) :
    ∃ P, runs t P ∧ (∀ b, x ∈ b → P b) ∧ (∀ b, y ∈ b → P b) ∧
      ∀ b, P b → meets S b := by
  sorry

theorem connected_trace {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (hs : ConnectedWithin R S) : runs t (meets S) := by
  sorry

theorem minor_bound {V : Type} (R : V → V → Prop) (k n : ℕ)
    (h : Width R k) (C : CliqueMinor R n) : n ≤ k+1 := by
  sorry

theorem width_attained {V : Type} [Fintype V] (R : V → V → Prop) :
    Width R (treewidth R) := by
  sorry

theorem width_min {V : Type} (R : V → V → Prop) (k : ℕ)
    (hk : Width R k) : treewidth R ≤ k := by
  sorry

theorem width_mono {V : Type} (R S : V → V → Prop)
    (h : ∀ u v, R u v → S u v) (k : ℕ) (hw : Width S k) : Width R k := by
  sorry

theorem treewidth_minor {V : Type} [Fintype V] (R : V → V → Prop) (n : ℕ)
    (C : CliqueMinor R n) : n - 1 ≤ treewidth R := by
  sorry

theorem occurs_patch {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (a : Finset V) : occurs (patch f t) a ↔ ∃ b, occurs t b ∧ f b = a := by
  sorry

theorem patch_hit {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : hit (patch f t) P) : hit t (fun b => P (f b)) := by
  sorry

theorem patch_runs {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : runs t (fun b => P (f b))) : runs (patch f t) P := by
  sorry

theorem patch_linked {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (h : linked t) : linked (patch f t) := by
  sorry

theorem patch_ready {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (k : ℕ) (h : Ready t k) (hs : ∀ b, (f b).card ≤ b.card)
    (hr : ∀ v, runs t (fun b => v ∈ f b)) : Ready (patch f t) k := by
  sorry

theorem splice_ready {V : Type} (l r : Bags V) (b c : Finset V)
    (k : ℕ) (hl : Ready l k) (hr : Ready r k) (hb : occurs l b) (hc : occurs r c)
    (h : ∀ v, hit l (fun z => v ∈ z) → hit r (fun z => v ∈ z) → v ∈ b ∧ v ∈ c) :
    Ready (.splice l r b c) k := by
  sorry

theorem runs_false {V : Type} (t : Bags V) : runs t (fun _ => False) := by
  sorry

theorem restricted_mem {V : Type} (D : V → Prop) (b : Finset V) (v : V) :
    v ∈ restricted D b ↔ v ∈ b ∧ D v := by
  sorry

theorem restrict_ready {V : Type} (t : Bags V) (D : V → Prop) (k : ℕ)
    (h : Ready t k) : Ready (patch (restricted D) t) k := by
  sorry

theorem squeeze_mem {V : Type} (D : V → Prop) (r p : V)
    (hr : D r) (b : Finset V) (v : V) :
    v ∈ squeeze D r p b ↔ (v ∈ b ∧ ¬D v) ∨ (r ∈ b ∧ v = p) := by
  sorry

theorem squeeze_ready {V : Type} (t : Bags V) (D : V → Prop) (r p : V)
    (hr : D r) (hp : ¬ D p) (k : ℕ) (h : Ready t k) (he : pairBag t p r) :
    Ready (patch (squeeze D r p) t) k := by
  sorry

theorem tripod_mem {V : Type} (p q r v : V) :
    v ∈ tripod p q r ↔ v = p ∨ v = q ∨ v = r := by
  sorry

theorem tripod_ready {V : Type} (p q r : V) (k : ℕ) (hk : 2 ≤ k) :
    Ready (.tip (tripod p q r)) k := by
  sorry

theorem attachment_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (.splice (patch (squeeze D r p) t) (.tip (tripod p q r))
      (squeeze D r p u) (tripod p q r)) k := by
  sorry

theorem retrofit_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (retrofit t D p q r u u) k := by
  sorry

theorem retained_pair {V : Type} (t : Bags V) (D : V → Prop) (p q r : V)
    (hr : D r) (u : Finset V) (x y : V) (hxy : pairBag t x y)
    (ha : (D x ∧ D y) ∨ (¬ D x ∧ ¬ D y) ∨ (x ∈ tripod p q r ∧ y ∈ tripod p q r)) :
    pairBag (retrofit t D p q r u u) x y := by
  sorry

theorem add_marriage {V : Type} (R S : V → V → Prop) (D : V → Prop) (p q r : V)
    (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Width R k) (hpr : R p r) (hqr : R q r)
    (hs : ∀ x y, S x y → (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (R x y ∧ (D x ↔ D y))) : Width S k := by
  sorry

theorem root_not_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : ¬Hybrid A o := by
  sorry

theorem two_parents {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) (u v y : V) (hu : A u y) (hv : A v y) (hne : u ≠ v) :
    Hybrid A y := by
  sorry

theorem hybrid_child {V : Type} (A : V → V → Prop) (o : V) (h : BinaryNetwork A o)
    (r : V) (hr : Hybrid A r) : One A r := by
  sorry

theorem binary_bicombining {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : Bicombining A o := by
  sorry

theorem outside_parent {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r p : V) (ha : A p r) : ¬Down A r p := by
  sorry

theorem mismatch_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r x y : V) (ha : A x y) (hn : y ≠ r)
    (hx : ¬ Down A r x) (hy : Down A r y) :
    Hybrid A y ∧ ∃ z, Down A r z ∧ A z y ∧ x ≠ z := by
  sorry

theorem tree_edge_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (ht : ¬ Hybrid A y) : Down A r x ↔ Down A r y := by
  sorry

theorem tree_walk_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (v x y : V)
    (ha : Relation.ReflTransGen (TreeEdgeAvoid A v) x y) :
    Down A r x ↔ Down A r y := by
  sorry

theorem galled_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : Galled A) : ClosedCuts A := by
  sorry

theorem root_path_outside {V : Type} (A : V → V → Prop) (o r x : V)
    (h : Relation.ReflTransGen A o x) (hx : ¬Down A r x) :
    Relation.ReflTransGen (fun u v => ¬Down A r u ∧ ¬Down A r v ∧ A u v) o x := by
  sorry

theorem touches_inside {V : Type} (R : V → V → Prop) (P : V → Prop)
    (h : ∀ x y, R x y → P x ∧ P y) (x : V) (hx : touches R x) : P x := by
  sorry

theorem mismatch_blob {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (hn : y ≠ r) (hx : ¬Down A r x) (hy : Down A r y) :
    SameBlob A r y := by
  sorry

theorem blob_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : BlobGalled A) : ClosedCuts A := by
  sorry

theorem child_cut {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (x y : V) (hxy : Undirected A x y)
    (hx : ¬ (Down A r x ∧ x ≠ r)) (hy : Down A r y ∧ y ≠ r) :
    x = r ∧ y = c := by
  sorry

theorem path_uses_child {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (R : V → V → Prop) (he : ∀ x y, R x y → Undirected A x y)
    (y : V) (hpath : Relation.ReflTransGen R r y) (hy : Down A r y ∧ y ≠ r) : R r c := by
  sorry

theorem blob_criterion {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) : BlobGalled A ↔ ClosedCuts A := by
  sorry

theorem parent_route {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (p q r : V) (hp : A p r) (hq : A q r) :
    Relation.ReflTransGen (off (Undirected A) r) p q := by
  sorry

theorem first_contact {V : Type} (R : V → V → Prop) (p q u : V)
    (hpq : p ≠ q) (h : Relation.ReflTransGen R p u) :
    Relation.ReflTransGen (off R q) p u ∨
      ∃ v, Relation.ReflTransGen (off R q) p v ∧ R v q := by
  sorry

theorem cycle_bag {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (p q r : V) (hp : R p r) (hq : R q r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : Relation.ReflTransGen (off R r) p q) : 2 ≤ k := by
  sorry

theorem hybrid_width {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (r : V) (hr : Hybrid A r) (k : ℕ) (hw : Width (Undirected A) k) : 2 ≤ k := by
  sorry

theorem moral_contains {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (x y : V) (hxy : Undirected A x y) : Moral A x y := by
  sorry

theorem marriage_cases {V : Type} (A : V → V → Prop) (hc : ClosedCuts A)
    (r p q : V) (hr : Hybrid A r) (hpar : ∀ v, A v r ↔ v = p ∨ v = q)
    (H : Finset V) [DecidableEq V] (x y : V)
    (h : married A (insert r H) x y) :
    (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (married A H x y ∧ (Down A r x ↔ Down A r y)) := by
  sorry

theorem step_width {V : Type} [DecidableEq V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V) (r : V)
    (k : ℕ) (hw : Width (married A H) k) : Width (married A (insert r H)) k := by
  sorry

theorem partial_width {V : Type} (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V)
    (k : ℕ) : Width (married A H) k ↔ Width (Undirected A) k := by
  sorry

theorem moral_width {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A)
    (k : ℕ) : Width (Moral A) k ↔ Width (Undirected A) k := by
  sorry

theorem exact_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  sorry

theorem blob_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : BlobGalled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  sorry

theorem galled_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : Galled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  sorry

theorem slots_pos {n : ℕ} (hn : 0 < n) : 0 < slots n := by
  sorry

theorem serial_val {n : ℕ} (p : Incidence n) :
    (serial n p).val = p.2.2.val + 2 * p.2.1.val + (n * 2) * p.1.val := by
  sorry

theorem target_left {n : ℕ} (h : Pair n) : target (leftPort h) = h := by
  sorry

theorem target_right {n : ℕ} (h : Pair n) : target (rightPort h) = h := by
  sorry

theorem left_ne_right {n : ℕ} (h : Pair n) : leftPort h ≠ rightPort h := by
  sorry

theorem target_fibre {n : ℕ} (p : Incidence n) (h : Pair n) :
    target p = h ↔ p = leftPort h ∨ p = rightPort h := by
  sorry

theorem arc_to_port {n : ℕ} (u : Vertex n) (p : Incidence n) :
    Arc u (.port p) ↔ u = .spine (serial n p) := by
  sorry

theorem arc_to_bud {n : ℕ} (u : Vertex n) (p : Incidence n) :
    Arc u (.bud p) ↔ u = .port p := by
  sorry

theorem arc_to_hybrid {n : ℕ} (u : Vertex n) (h : Pair n) :
    Arc u (.hybrid h) ↔ u = .port (leftPort h) ∨ u = .port (rightPort h) := by
  sorry

theorem arc_to_tip {n : ℕ} (u : Vertex n) (h : Pair n) :
    Arc u (.tip h) ↔ u = .hybrid h := by
  sorry

theorem arc_from_port {n : ℕ} (p : Incidence n) (v : Vertex n) :
    Arc (.port p) v ↔ v = .bud p ∨ v = .hybrid (target p) := by
  sorry

theorem arc_from_hybrid {n : ℕ} (h : Pair n) (v : Vertex n) :
    Arc (.hybrid h) v ↔ v = .tip h := by
  sorry

theorem bud_leaf {n : ℕ} (p : Incidence n) : Leaf Arc (.bud p) := by
  sorry

theorem tip_leaf {n : ℕ} (p : Pair n) : Leaf Arc (.tip p) := by
  sorry

theorem tail_leaf {n : ℕ} : Leaf (@Arc n) .tail := by
  sorry

theorem atMostOne_not_two {V : Type*} {R : V → V → Prop} {v : V}
    (h : ∀ a b, R v a → R v b → a = b) : ¬ Two R v := by
  sorry

theorem not_hybrid_spine {n : ℕ} (k : Fin (slots n)) : ¬ Hybrid Arc (.spine k) := by
  sorry

theorem not_hybrid_port {n : ℕ} (p : Incidence n) : ¬ Hybrid Arc (.port p) := by
  sorry

theorem not_hybrid_bud {n : ℕ} (p : Incidence n) : ¬ Hybrid Arc (.bud p) := by
  sorry

theorem not_hybrid_tip {n : ℕ} (p : Pair n) : ¬ Hybrid Arc (.tip p) := by
  sorry

theorem not_hybrid_tail {n : ℕ} : ¬ Hybrid (@Arc n) .tail := by
  sorry

theorem is_hybrid {n : ℕ} (h : Pair n) : Hybrid Arc (.hybrid h) := by
  sorry

theorem hybrid_iff {n : ℕ} (v : Vertex n) : Hybrid Arc v ↔ ∃ h, v = .hybrid h := by
  sorry

theorem one_parent_port {n : ℕ} (p : Incidence n) : One (fun a b => Arc b a) (.port p) := by
  sorry

theorem one_parent_bud {n : ℕ} (p : Incidence n) : One (fun a b => Arc b a) (.bud p) := by
  sorry

theorem one_parent_tip {n : ℕ} (p : Pair n) : One (fun a b => Arc b a) (.tip p) := by
  sorry

theorem one_parent_spine {n : ℕ} (k : Fin (slots n)) (hk : k.val ≠ 0) :
    One (fun a b => Arc b a) (.spine k) := by
  sorry

theorem one_parent_tail {n : ℕ} (hn : 0 < n) : One (fun a b => Arc b a) (.tail : Vertex n) := by
  sorry

theorem port_two_children {n : ℕ} (p : Incidence n) : Two Arc (.port p) := by
  sorry

theorem hybrid_one_child {n : ℕ} (h : Pair n) : One Arc (.hybrid h) := by
  sorry

theorem spine_two_children {n : ℕ} (k : Fin (slots n)) : Two Arc (.spine k) := by
  sorry

theorem rank_increases {n : ℕ} {u v : Vertex n} (h : Arc u v) : rank u < rank v := by
  sorry

theorem acyclic {n : ℕ} (v : Vertex n) : ¬ Relation.TransGen Arc v v := by
  sorry

theorem root_no_parent {n : ℕ} (hn : 0 < n) (v : Vertex n) : ¬ Arc v (root n hn) := by
  sorry

theorem nonroot_parent {n : ℕ} (hn : 0 < n) (v : Vertex n) (hv : v ≠ root n hn) :
    ∃ u, Arc u v := by
  sorry

theorem all_reachable {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    Relation.ReflTransGen Arc (root n hn) v := by
  sorry

theorem binary_network {n : ℕ} (hn : 0 < n) : BinaryNetwork (@Arc n) (root n hn) := by
  sorry

theorem tree_child {n : ℕ} : TreeChild (@Arc n) := by
  sorry

theorem time_respects_arcs {n : ℕ} (u v : Vertex n) (ha : Arc u v) :
    (Hybrid Arc v → time u = time v) ∧ (¬ Hybrid Arc v → time u < time v) := by
  sorry

theorem temporal {n : ℕ} : Temporal (@Arc n) := by
  sorry

theorem common_leaf_time {n : ℕ} (v : Vertex n) (hv : Leaf Arc v) : time v = slots n + 1 := by
  sorry

theorem contemporaneous_temporal {n : ℕ} : ContemporaneousTemporal (@Arc n) := by
  sorry

theorem hybrid_children_are_leaves {n : ℕ} (r : Vertex n) (hr : Hybrid Arc r)
    (v : Vertex n) (hv : Arc r v) : Leaf Arc v := by
  sorry

theorem no_hybrid_ancestor {n : ℕ} (r s : Vertex n) (hr : Hybrid Arc r) (hs : Hybrid Arc s) :
    ¬ Relation.TransGen Arc r s := by
  sorry

theorem spine_chain {n : ℕ} (R : Vertex n → Vertex n → Prop)
    (a b : Fin (slots n)) (hab : a.val ≤ b.val)
    (step : ∀ u v : Fin (slots n), a.val ≤ u.val → v.val ≤ b.val →
      u.val + 1 = v.val → R (.spine u) (.spine v)) :
    Relation.ReflTransGen R (.spine a) (.spine b) := by
  sorry

theorem reverse_reach {V : Type*} {R : V → V → Prop}
    (hs : ∀ a b, R a b → R b a) {u v : V} (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen R v u := by
  sorry

theorem treeEdgeAvoid_symm {n : ℕ} (r u v : Vertex n) (h : TreeEdgeAvoid Arc r u v) :
    TreeEdgeAvoid Arc r v u := by
  sorry

theorem root_to_port_tree_edges {n : ℕ} (hn : 0 < n) (h : Pair n) (p : Incidence n) :
    Relation.ReflTransGen (TreeEdgeAvoid Arc (.hybrid h)) (root n hn) (.port p) := by
  sorry

theorem galled {n : ℕ} (hn : 0 < n) : Galled (@Arc n) := by
  sorry

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 8 * n ^ 2 + 1 := by
  sorry

theorem hybrid_count (n : ℕ) :
    Fintype.card {v : Vertex n // Hybrid Arc v} = n ^ 2 := by
  sorry

theorem leaf_count (n : ℕ) :
    Fintype.card {v : Vertex n // Leaf Arc v} = 3 * n ^ 2 + 1 := by
  sorry

theorem firstSpine_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (firstSpine hn i).val = i.val * (n * 2) := by
  sorry

theorem branch_spine_iff {n : ℕ} (hn : 0 < n) (i : Fin n) (k : Fin (slots n)) :
    .spine k ∈ branch i ↔ i.val * (n * 2) ≤ k.val ∧ k.val < i.val * (n * 2) + n * 2 := by
  sorry

theorem firstSpine_mem {n : ℕ} (hn : 0 < n) (i : Fin n) :
    .spine (firstSpine hn i) ∈ branch i := by
  sorry

theorem serial_spine_mem {n : ℕ} (p : Incidence n) :
    .spine (serial n p) ∈ branch p.1 := by
  sorry

theorem from_first_spine {n : ℕ} (hn : 0 < n) (i : Fin n) (k : Fin (slots n))
    (hk : .spine k ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.spine k) := by
  sorry

theorem from_first_to_port {n : ℕ} (hn : 0 < n) (i : Fin n) (p : Incidence n) (hp : p.1 = i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.port p) := by
  sorry

theorem from_first_to_member {n : ℕ} (hn : 0 < n) (i : Fin n) (v : Vertex n)
    (hv : v ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) v := by
  sorry

theorem branch_connected {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ConnectedWithin (Undirected Arc) (branch i) := by
  sorry

theorem branches_disjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Disjoint (branch i) (branch j) := by
  sorry

theorem branches_touch {n : ℕ} (i j : Fin n) :
    ∃ u ∈ branch i, ∃ v ∈ branch j, Undirected Arc u v := by
  sorry

theorem moral_of_undirected {n : ℕ} {u v : Vertex n} (h : Undirected Arc u v) : Moral Arc u v := by
  sorry

theorem arbitrary_clique_minors (n : ℕ) (hn : 0 < n) :
    BinaryNetwork (@Arc n) (root n hn) ∧ TreeChild (@Arc n) ∧ Temporal (@Arc n) ∧
    ContemporaneousTemporal (@Arc n) ∧ Galled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    Nonempty (CliqueMinor (Undirected (@Arc n)) n) ∧
    Nonempty (CliqueMinor (Moral (@Arc n)) n) := by
  sorry

theorem witness_width (n : ℕ) (hn : 0 < n) :
    BlobGalled (@Arc n) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    n - 1 ≤ treewidth (Moral (@Arc n)) ∧ n - 1 ≤ treewidth (Undirected (@Arc n)) := by
  sorry

theorem unbounded (k : ℕ) :
    let n := k+2
    BinaryNetwork (@Arc n) (root n (Nat.succ_pos (k+1))) ∧
    TreeChild (@Arc n) ∧ ContemporaneousTemporal (@Arc n) ∧
    Galled (@Arc n) ∧ BlobGalled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    (∀ r s, Hybrid (@Arc n) r → Hybrid (@Arc n) s → ¬ Relation.TransGen Arc r s) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    k < treewidth (Moral (@Arc n)) := by
  sorry

theorem fan_bud {n : ℕ} (x : Fan n) (j : Option (Fin n)) :
    fanArc x (.bud j) ↔ x = support j := by
  sorry

theorem fan_root {n : ℕ} (x : Fan n) : ¬ fanArc x .source := by
  sorry

theorem fan_arm {n : ℕ} (x : Fan n) (i : Fin n) :
    fanArc x (.arm i) ↔ x = .source := by
  sorry

theorem fan_hybrid {n : ℕ} (x : Fan n) :
    fanArc x .merge ↔ ∃ i, x = .arm i := by
  sorry

theorem fan_parent_count (n : ℕ) :
    (∀ x : Fan n, x ∈ fanParents n ↔ fanArc x .merge) ∧ (fanParents n).card = n := by
  sorry

theorem fan_multiple (n : ℕ) (hn : 2 ≤ n) (v : Fan n) :
    Multiple fanArc v ↔ v = .merge := by
  sorry

theorem fan_children (n : ℕ) :
    (∀ v : Fan n, fanArc .source v ↔ ∃ i, v = .arm i) ∧
    (∀ i (v : Fan n), fanArc (.arm i) v ↔ v = .merge ∨ v = .bud (some i)) ∧
    (∀ v : Fan n, fanArc .merge v ↔ v = .bud none) ∧
    (∀ j : Option (Fin n), Leaf fanArc (.bud j)) := by
  sorry

theorem fan_rank (n : ℕ) (x y : Fan n) (h : fanArc x y) : fanRank x < fanRank y := by
  sorry

theorem fan_structure (n : ℕ) (hn : 2 ≤ n) :
    (∀ v : Fan n, ¬Relation.TransGen fanArc v v) ∧
    (∀ v : Fan n, Relation.ReflTransGen fanArc .source v) ∧
    (∀ v : Fan n, ¬Leaf fanArc v → ∃ w, fanArc v w ∧ ¬Multiple fanArc w) ∧
    (∀ v : Fan n, Leaf fanArc v → fanTime v = 2) ∧
    (∀ x y : Fan n, fanArc x y → (Multiple fanArc y → fanTime x = fanTime y) ∧
      (¬ Multiple fanArc y → fanTime x < fanTime y)) ∧
    (∀ r s : Fan n, Multiple fanArc r → Multiple fanArc s → ¬Relation.TransGen fanArc r s) := by
  sorry

theorem append_ready {V : Type} (t : Bags V) (k : ℕ) (h : Ready t k)
    (a b : Finset V) (ha : occurs t a) (hs : b.card ≤ k+1)
    (hc : ∀ x, x ∈ b → hit t (fun z => x ∈ z) → x ∈ a) :
    Ready (.splice t (.tip b) a b) k := by
  sorry

theorem arm_bags (n : ℕ) (S : Finset (Fin n)) :
    ∃ t : Bags (Fan n), Ready t 2 ∧ occurs t {.source,.merge} ∧
    (∀ i ∈ S, occurs t {.source,.merge,.arm i}) ∧
    (∀ i ∉ S, ¬hit t (fun b => Fan.arm i ∈ b)) ∧
    ∀ j b, occurs t b → Fan.bud j ∉ b := by
  sorry

theorem fan_underlying_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t 2 False := by
  sorry

theorem fan_moral_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t n True := by
  sorry

theorem fan_support {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (moral : Prop)
    (h : fanFrame t k moral) (j : Option (Fin n)) : hit t (fun b => support j ∈ b) := by
  sorry

theorem fan_extend {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (S : Finset (Option (Fin n))) :
    ∃ u, Ready u k ∧ (∀ b, occurs t b → occurs u b) ∧
      (∀ j ∈ S, pairBag u (support j) (.bud j)) ∧
      ∀ j ∉ S, ¬hit u (fun b => Fan.bud j ∈ b) := by
  sorry

theorem frame_width {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (R : Fan n → Fan n → Prop)
    (hR : ∀ x y, R x y → Undirected fanArc x y ∨
      (moral ∧ ∃ i j, x = .arm i ∧ y = .arm j)) : Width R k := by
  sorry

theorem fan_upper (n : ℕ) (hn : 2 ≤ n) :
    Width (Undirected (@fanArc n)) 2 ∧ Width (Moral (@fanArc n)) n := by
  sorry

theorem fan_lower (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ treewidth (Undirected (@fanArc n)) ∧ n ≤ treewidth (Moral (@fanArc n)) := by
  sorry

theorem fan_widths (n : ℕ) (hn : 2 ≤ n) :
    treewidth (Undirected (@fanArc n)) = 2 ∧ treewidth (Moral (@fanArc n)) = n := by
  sorry

end GalledMinorsChallenge
