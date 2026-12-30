module

public import GalledMinors.MoralWidth
public import GalledMinors.FanWidth

@[expose] public section
namespace GalledMinorsChallenge
open GalledMinors GalledMinors.Vertex

theorem hit_splice {V : Type} (l r : Bags V) (b c : Finset V) (P : Finset V → Prop) :
    hit (.splice l r b c) P ↔ hit l P ∨ hit r P := by
  exact GalledMinors.hit_splice l r b c P

theorem overlap_parts {V : Type} (l r : Bags V) (b c : Finset V)
    (hl : linked (.splice l r b c)) (P Q : Finset V → Prop)
    (hp : runs (.splice l r b c) P) (hq : runs (.splice l r b c) Q)
    (ho : hit (.splice l r b c) (fun x => P x ∧ Q x)) :
    (hit l P → hit l Q → hit l (fun x => P x ∧ Q x)) ∧
    (hit r P → hit r Q → hit r (fun x => P x ∧ Q x)) := by
  exact GalledMinors.overlap_parts l r b c hl P Q hp hq ho

theorem runs_union {V : Type} (t : Bags V) (h : linked t) (P Q : Finset V → Prop)
    (hp : runs t P) (hq : runs t Q)
    (ho : hit t P → hit t Q → hit t (fun x => P x ∧ Q x)) :
    runs t (fun x => P x ∨ Q x) := by
  exact GalledMinors.runs_union t h P Q hp hq ho

theorem runs_of_pairs {V : Type} (t : Bags V) (P : Finset V → Prop)
    (h : ∀ b c, occurs t b → occurs t c → P b → P c →
      ∃ Q, runs t Q ∧ Q b ∧ Q c ∧ ∀ z, Q z → P z) : runs t P := by
  exact GalledMinors.runs_of_pairs t P h

theorem bag_helly {V I : Type} (t : Bags V) (h : linked t) (P : I → Finset V → Prop)
    (hc : ∀ i, runs t (P i)) (ho : ∀ i j, hit t (fun x => P i x ∧ P j x)) :
    ∃ b, occurs t b ∧ ∀ i, P i b := by
  exact GalledMinors.bag_helly t h P hc ho

theorem path_predicate {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (x y : V) (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x y) :
    ∃ P, runs t P ∧ (∀ b, x ∈ b → P b) ∧ (∀ b, y ∈ b → P b) ∧
      ∀ b, P b → meets S b := by
  exact GalledMinors.path_predicate R t k ht he S x y hx h

theorem connected_trace {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (hs : ConnectedWithin R S) : runs t (meets S) := by
  exact GalledMinors.connected_trace R t k ht he S hs

theorem minor_bound {V : Type} (R : V → V → Prop) (k n : ℕ)
    (h : Width R k) (C : CliqueMinor R n) : n ≤ k+1 := by
  exact GalledMinors.minor_bound R k n h C

theorem width_attained {V : Type} [Fintype V] (R : V → V → Prop) :
    Width R (treewidth R) := by
  exact GalledMinors.width_attained R

theorem width_min {V : Type} (R : V → V → Prop) (k : ℕ)
    (hk : Width R k) : treewidth R ≤ k := by
  exact GalledMinors.width_min R k hk

theorem width_mono {V : Type} (R S : V → V → Prop)
    (h : ∀ u v, R u v → S u v) (k : ℕ) (hw : Width S k) : Width R k := by
  exact GalledMinors.width_mono R S h k hw

theorem treewidth_minor {V : Type} [Fintype V] (R : V → V → Prop) (n : ℕ)
    (C : CliqueMinor R n) : n - 1 ≤ treewidth R := by
  exact GalledMinors.treewidth_minor R n C

theorem occurs_patch {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (a : Finset V) : occurs (patch f t) a ↔ ∃ b, occurs t b ∧ f b = a := by
  exact GalledMinors.occurs_patch f t a

theorem patch_hit {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : hit (patch f t) P) : hit t (fun b => P (f b)) := by
  exact GalledMinors.patch_hit f t P h

theorem patch_runs {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : runs t (fun b => P (f b))) : runs (patch f t) P := by
  exact GalledMinors.patch_runs f t P h

theorem patch_linked {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (h : linked t) : linked (patch f t) := by
  exact GalledMinors.patch_linked f t h

theorem patch_ready {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (k : ℕ) (h : Ready t k) (hs : ∀ b, (f b).card ≤ b.card)
    (hr : ∀ v, runs t (fun b => v ∈ f b)) : Ready (patch f t) k := by
  exact GalledMinors.patch_ready f t k h hs hr

theorem splice_ready {V : Type} (l r : Bags V) (b c : Finset V)
    (k : ℕ) (hl : Ready l k) (hr : Ready r k) (hb : occurs l b) (hc : occurs r c)
    (h : ∀ v, hit l (fun z => v ∈ z) → hit r (fun z => v ∈ z) → v ∈ b ∧ v ∈ c) :
    Ready (.splice l r b c) k := by
  exact GalledMinors.splice_ready l r b c k hl hr hb hc h

theorem runs_false {V : Type} (t : Bags V) : runs t (fun _ => False) := by
  exact GalledMinors.runs_false t

theorem restricted_mem {V : Type} (D : V → Prop) (b : Finset V) (v : V) :
    v ∈ restricted D b ↔ v ∈ b ∧ D v := by
  exact GalledMinors.restricted_mem D b v

theorem restrict_ready {V : Type} (t : Bags V) (D : V → Prop) (k : ℕ)
    (h : Ready t k) : Ready (patch (restricted D) t) k := by
  exact GalledMinors.restrict_ready t D k h

theorem squeeze_mem {V : Type} (D : V → Prop) (r p : V)
    (hr : D r) (b : Finset V) (v : V) :
    v ∈ squeeze D r p b ↔ (v ∈ b ∧ ¬D v) ∨ (r ∈ b ∧ v = p) := by
  exact GalledMinors.squeeze_mem D r p hr b v

theorem squeeze_ready {V : Type} (t : Bags V) (D : V → Prop) (r p : V)
    (hr : D r) (hp : ¬ D p) (k : ℕ) (h : Ready t k) (he : pairBag t p r) :
    Ready (patch (squeeze D r p) t) k := by
  exact GalledMinors.squeeze_ready t D r p hr hp k h he

theorem tripod_mem {V : Type} (p q r v : V) :
    v ∈ tripod p q r ↔ v = p ∨ v = q ∨ v = r := by
  exact GalledMinors.tripod_mem p q r v

theorem tripod_ready {V : Type} (p q r : V) (k : ℕ) (hk : 2 ≤ k) :
    Ready (.tip (tripod p q r)) k := by
  exact GalledMinors.tripod_ready p q r k hk

theorem attachment_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (.splice (patch (squeeze D r p) t) (.tip (tripod p q r))
      (squeeze D r p u) (tripod p q r)) k := by
  exact GalledMinors.attachment_ready t D p q r hr hp hq k hk h he u hu hru hqu

theorem retrofit_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (retrofit t D p q r u u) k := by
  exact GalledMinors.retrofit_ready t D p q r hr hp hq k hk h he u hu hru hqu

theorem retained_pair {V : Type} (t : Bags V) (D : V → Prop) (p q r : V)
    (hr : D r) (u : Finset V) (x y : V) (hxy : pairBag t x y)
    (ha : (D x ∧ D y) ∨ (¬ D x ∧ ¬ D y) ∨ (x ∈ tripod p q r ∧ y ∈ tripod p q r)) :
    pairBag (retrofit t D p q r u u) x y := by
  exact GalledMinors.retained_pair t D p q r hr u x y hxy ha

theorem add_marriage {V : Type} (R S : V → V → Prop) (D : V → Prop) (p q r : V)
    (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Width R k) (hpr : R p r) (hqr : R q r)
    (hs : ∀ x y, S x y → (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (R x y ∧ (D x ↔ D y))) : Width S k := by
  exact GalledMinors.add_marriage R S D p q r hr hp hq k hk h hpr hqr hs

theorem root_not_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : ¬Hybrid A o := by
  exact GalledMinors.root_not_hybrid A o h

theorem two_parents {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) (u v y : V) (hu : A u y) (hv : A v y) (hne : u ≠ v) :
    Hybrid A y := by
  exact GalledMinors.two_parents A o h u v y hu hv hne

theorem hybrid_child {V : Type} (A : V → V → Prop) (o : V) (h : BinaryNetwork A o)
    (r : V) (hr : Hybrid A r) : One A r := by
  exact GalledMinors.hybrid_child A o h r hr

theorem binary_bicombining {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : Bicombining A o := by
  exact GalledMinors.binary_bicombining A o h

theorem outside_parent {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r p : V) (ha : A p r) : ¬Down A r p := by
  exact GalledMinors.outside_parent A o h r p ha

theorem mismatch_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r x y : V) (ha : A x y) (hn : y ≠ r)
    (hx : ¬ Down A r x) (hy : Down A r y) :
    Hybrid A y ∧ ∃ z, Down A r z ∧ A z y ∧ x ≠ z := by
  exact GalledMinors.mismatch_hybrid A o h r x y ha hn hx hy

theorem tree_edge_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (ht : ¬ Hybrid A y) : Down A r x ↔ Down A r y := by
  exact GalledMinors.tree_edge_side A o h r hr x y ha ht

theorem tree_walk_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (v x y : V)
    (ha : Relation.ReflTransGen (TreeEdgeAvoid A v) x y) :
    Down A r x ↔ Down A r y := by
  exact GalledMinors.tree_walk_side A o h r hr v x y ha

theorem galled_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : Galled A) : ClosedCuts A := by
  exact GalledMinors.galled_cuts A o h hg

theorem root_path_outside {V : Type} (A : V → V → Prop) (o r x : V)
    (h : Relation.ReflTransGen A o x) (hx : ¬Down A r x) :
    Relation.ReflTransGen (fun u v => ¬Down A r u ∧ ¬Down A r v ∧ A u v) o x := by
  exact GalledMinors.root_path_outside A o r x h hx

theorem touches_inside {V : Type} (R : V → V → Prop) (P : V → Prop)
    (h : ∀ x y, R x y → P x ∧ P y) (x : V) (hx : touches R x) : P x := by
  exact GalledMinors.touches_inside R P h x hx

theorem mismatch_blob {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (hn : y ≠ r) (hx : ¬Down A r x) (hy : Down A r y) :
    SameBlob A r y := by
  exact GalledMinors.mismatch_blob A o h r hr x y ha hn hx hy

theorem blob_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : BlobGalled A) : ClosedCuts A := by
  exact GalledMinors.blob_cuts A o h hg

theorem child_cut {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (x y : V) (hxy : Undirected A x y)
    (hx : ¬ (Down A r x ∧ x ≠ r)) (hy : Down A r y ∧ y ≠ r) :
    x = r ∧ y = c := by
  exact GalledMinors.child_cut A o h hc r hr c hu x y hxy hx hy

theorem path_uses_child {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (R : V → V → Prop) (he : ∀ x y, R x y → Undirected A x y)
    (y : V) (hpath : Relation.ReflTransGen R r y) (hy : Down A r y ∧ y ≠ r) : R r c := by
  exact GalledMinors.path_uses_child A o h hc r hr c hu R he y hpath hy

theorem blob_criterion {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) : BlobGalled A ↔ ClosedCuts A := by
  exact GalledMinors.blob_criterion A o h

theorem parent_route {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (p q r : V) (hp : A p r) (hq : A q r) :
    Relation.ReflTransGen (off (Undirected A) r) p q := by
  exact GalledMinors.parent_route A o h p q r hp hq

theorem first_contact {V : Type} (R : V → V → Prop) (p q u : V)
    (hpq : p ≠ q) (h : Relation.ReflTransGen R p u) :
    Relation.ReflTransGen (off R q) p u ∨
      ∃ v, Relation.ReflTransGen (off R q) p v ∧ R v q := by
  exact GalledMinors.first_contact R p q u hpq h

theorem cycle_bag {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (p q r : V) (hp : R p r) (hq : R q r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : Relation.ReflTransGen (off R r) p q) : 2 ≤ k := by
  exact GalledMinors.cycle_bag R t k ht he p q r hp hq hpq hpr hqr hr

theorem hybrid_width {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (r : V) (hr : Hybrid A r) (k : ℕ) (hw : Width (Undirected A) k) : 2 ≤ k := by
  exact GalledMinors.hybrid_width A o h r hr k hw

theorem moral_contains {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (x y : V) (hxy : Undirected A x y) : Moral A x y := by
  exact GalledMinors.moral_contains A o h x y hxy

theorem marriage_cases {V : Type} (A : V → V → Prop) (hc : ClosedCuts A)
    (r p q : V) (hr : Hybrid A r) (hpar : ∀ v, A v r ↔ v = p ∨ v = q)
    (H : Finset V) [DecidableEq V] (x y : V)
    (h : married A (insert r H) x y) :
    (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (married A H x y ∧ (Down A r x ↔ Down A r y)) := by
  exact GalledMinors.marriage_cases A hc r p q hr hpar H x y h

theorem step_width {V : Type} [DecidableEq V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V) (r : V)
    (k : ℕ) (hw : Width (married A H) k) : Width (married A (insert r H)) k := by
  exact GalledMinors.step_width A o h hc H r k hw

theorem partial_width {V : Type} (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V)
    (k : ℕ) : Width (married A H) k ↔ Width (Undirected A) k := by
  exact GalledMinors.partial_width A o h hc H k

theorem moral_width {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A)
    (k : ℕ) : Width (Moral A) k ↔ Width (Undirected A) k := by
  exact GalledMinors.moral_width A o h hc k

theorem exact_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  exact GalledMinors.exact_treewidth A o h hc

theorem blob_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : BlobGalled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  exact GalledMinors.blob_treewidth A o h hg

theorem galled_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : Galled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  exact GalledMinors.galled_treewidth A o h hg

theorem slots_pos {n : ℕ} (hn : 0 < n) : 0 < slots n := by
  exact GalledMinors.slots_pos hn

theorem serial_val {n : ℕ} (p : Incidence n) :
    (serial n p).val = p.2.2.val + 2 * p.2.1.val + (n * 2) * p.1.val := by
  exact GalledMinors.serial_val p

theorem target_left {n : ℕ} (h : Pair n) : target (leftPort h) = h := by
  exact GalledMinors.target_left h

theorem target_right {n : ℕ} (h : Pair n) : target (rightPort h) = h := by
  exact GalledMinors.target_right h

theorem left_ne_right {n : ℕ} (h : Pair n) : leftPort h ≠ rightPort h := by
  exact GalledMinors.left_ne_right h

theorem target_fibre {n : ℕ} (p : Incidence n) (h : Pair n) :
    target p = h ↔ p = leftPort h ∨ p = rightPort h := by
  exact GalledMinors.target_fibre p h

theorem arc_to_port {n : ℕ} (u : Vertex n) (p : Incidence n) :
    Arc u (.port p) ↔ u = .spine (serial n p) := by
  exact GalledMinors.arc_to_port u p

theorem arc_to_bud {n : ℕ} (u : Vertex n) (p : Incidence n) :
    Arc u (.bud p) ↔ u = .port p := by
  exact GalledMinors.arc_to_bud u p

theorem arc_to_hybrid {n : ℕ} (u : Vertex n) (h : Pair n) :
    Arc u (.hybrid h) ↔ u = .port (leftPort h) ∨ u = .port (rightPort h) := by
  exact GalledMinors.arc_to_hybrid u h

theorem arc_to_tip {n : ℕ} (u : Vertex n) (h : Pair n) :
    Arc u (.tip h) ↔ u = .hybrid h := by
  exact GalledMinors.arc_to_tip u h

theorem arc_from_port {n : ℕ} (p : Incidence n) (v : Vertex n) :
    Arc (.port p) v ↔ v = .bud p ∨ v = .hybrid (target p) := by
  exact GalledMinors.arc_from_port p v

theorem arc_from_hybrid {n : ℕ} (h : Pair n) (v : Vertex n) :
    Arc (.hybrid h) v ↔ v = .tip h := by
  exact GalledMinors.arc_from_hybrid h v

theorem bud_leaf {n : ℕ} (p : Incidence n) : Leaf Arc (.bud p) := by
  exact GalledMinors.bud_leaf p

theorem tip_leaf {n : ℕ} (p : Pair n) : Leaf Arc (.tip p) := by
  exact GalledMinors.tip_leaf p

theorem tail_leaf {n : ℕ} : Leaf (@Arc n) .tail := by
  exact GalledMinors.tail_leaf

theorem atMostOne_not_two {V : Type*} {R : V → V → Prop} {v : V}
    (h : ∀ a b, R v a → R v b → a = b) : ¬ Two R v := by
  exact GalledMinors.atMostOne_not_two h

theorem not_hybrid_spine {n : ℕ} (k : Fin (slots n)) : ¬ Hybrid Arc (.spine k) := by
  exact GalledMinors.not_hybrid_spine k

theorem not_hybrid_port {n : ℕ} (p : Incidence n) : ¬ Hybrid Arc (.port p) := by
  exact GalledMinors.not_hybrid_port p

theorem not_hybrid_bud {n : ℕ} (p : Incidence n) : ¬ Hybrid Arc (.bud p) := by
  exact GalledMinors.not_hybrid_bud p

theorem not_hybrid_tip {n : ℕ} (p : Pair n) : ¬ Hybrid Arc (.tip p) := by
  exact GalledMinors.not_hybrid_tip p

theorem not_hybrid_tail {n : ℕ} : ¬ Hybrid (@Arc n) .tail := by
  exact GalledMinors.not_hybrid_tail

theorem is_hybrid {n : ℕ} (h : Pair n) : Hybrid Arc (.hybrid h) := by
  exact GalledMinors.is_hybrid h

theorem hybrid_iff {n : ℕ} (v : Vertex n) : Hybrid Arc v ↔ ∃ h, v = .hybrid h := by
  exact GalledMinors.hybrid_iff v

theorem one_parent_port {n : ℕ} (p : Incidence n) : One (fun a b => Arc b a) (.port p) := by
  exact GalledMinors.one_parent_port p

theorem one_parent_bud {n : ℕ} (p : Incidence n) : One (fun a b => Arc b a) (.bud p) := by
  exact GalledMinors.one_parent_bud p

theorem one_parent_tip {n : ℕ} (p : Pair n) : One (fun a b => Arc b a) (.tip p) := by
  exact GalledMinors.one_parent_tip p

theorem one_parent_spine {n : ℕ} (k : Fin (slots n)) (hk : k.val ≠ 0) :
    One (fun a b => Arc b a) (.spine k) := by
  exact GalledMinors.one_parent_spine k hk

theorem one_parent_tail {n : ℕ} (hn : 0 < n) : One (fun a b => Arc b a) (.tail : Vertex n) := by
  exact GalledMinors.one_parent_tail hn

theorem port_two_children {n : ℕ} (p : Incidence n) : Two Arc (.port p) := by
  exact GalledMinors.port_two_children p

theorem hybrid_one_child {n : ℕ} (h : Pair n) : One Arc (.hybrid h) := by
  exact GalledMinors.hybrid_one_child h

theorem spine_two_children {n : ℕ} (k : Fin (slots n)) : Two Arc (.spine k) := by
  exact GalledMinors.spine_two_children k

theorem rank_increases {n : ℕ} {u v : Vertex n} (h : Arc u v) : rank u < rank v := by
  exact GalledMinors.rank_increases h

theorem acyclic {n : ℕ} (v : Vertex n) : ¬ Relation.TransGen Arc v v := by
  exact GalledMinors.acyclic v

theorem root_no_parent {n : ℕ} (hn : 0 < n) (v : Vertex n) : ¬ Arc v (root n hn) := by
  exact GalledMinors.root_no_parent hn v

theorem nonroot_parent {n : ℕ} (hn : 0 < n) (v : Vertex n) (hv : v ≠ root n hn) :
    ∃ u, Arc u v := by
  exact GalledMinors.nonroot_parent hn v hv

theorem all_reachable {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    Relation.ReflTransGen Arc (root n hn) v := by
  exact GalledMinors.all_reachable hn v

theorem binary_network {n : ℕ} (hn : 0 < n) : BinaryNetwork (@Arc n) (root n hn) := by
  exact GalledMinors.binary_network hn

theorem tree_child {n : ℕ} : TreeChild (@Arc n) := by
  exact GalledMinors.tree_child

theorem time_respects_arcs {n : ℕ} (u v : Vertex n) (ha : Arc u v) :
    (Hybrid Arc v → time u = time v) ∧ (¬ Hybrid Arc v → time u < time v) := by
  exact GalledMinors.time_respects_arcs u v ha

theorem temporal {n : ℕ} : Temporal (@Arc n) := by
  exact GalledMinors.temporal

theorem common_leaf_time {n : ℕ} (v : Vertex n) (hv : Leaf Arc v) : time v = slots n + 1 := by
  exact GalledMinors.common_leaf_time v hv

theorem contemporaneous_temporal {n : ℕ} : ContemporaneousTemporal (@Arc n) := by
  exact GalledMinors.contemporaneous_temporal

theorem hybrid_children_are_leaves {n : ℕ} (r : Vertex n) (hr : Hybrid Arc r)
    (v : Vertex n) (hv : Arc r v) : Leaf Arc v := by
  exact GalledMinors.hybrid_children_are_leaves r hr v hv

theorem no_hybrid_ancestor {n : ℕ} (r s : Vertex n) (hr : Hybrid Arc r) (hs : Hybrid Arc s) :
    ¬ Relation.TransGen Arc r s := by
  exact GalledMinors.no_hybrid_ancestor r s hr hs

theorem spine_chain {n : ℕ} (R : Vertex n → Vertex n → Prop)
    (a b : Fin (slots n)) (hab : a.val ≤ b.val)
    (step : ∀ u v : Fin (slots n), a.val ≤ u.val → v.val ≤ b.val →
      u.val + 1 = v.val → R (.spine u) (.spine v)) :
    Relation.ReflTransGen R (.spine a) (.spine b) := by
  exact GalledMinors.spine_chain R a b hab step

theorem reverse_reach {V : Type*} {R : V → V → Prop}
    (hs : ∀ a b, R a b → R b a) {u v : V} (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen R v u := by
  exact GalledMinors.reverse_reach hs h

theorem treeEdgeAvoid_symm {n : ℕ} (r u v : Vertex n) (h : TreeEdgeAvoid Arc r u v) :
    TreeEdgeAvoid Arc r v u := by
  exact GalledMinors.treeEdgeAvoid_symm r u v h

theorem root_to_port_tree_edges {n : ℕ} (hn : 0 < n) (h : Pair n) (p : Incidence n) :
    Relation.ReflTransGen (TreeEdgeAvoid Arc (.hybrid h)) (root n hn) (.port p) := by
  exact GalledMinors.root_to_port_tree_edges hn h p

theorem galled {n : ℕ} (hn : 0 < n) : Galled (@Arc n) := by
  exact GalledMinors.galled hn

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 8 * n ^ 2 + 1 := by
  exact GalledMinors.vertex_count n

theorem hybrid_count (n : ℕ) :
    Fintype.card {v : Vertex n // Hybrid Arc v} = n ^ 2 := by
  exact GalledMinors.hybrid_count n

theorem leaf_count (n : ℕ) :
    Fintype.card {v : Vertex n // Leaf Arc v} = 3 * n ^ 2 + 1 := by
  exact GalledMinors.leaf_count n

theorem firstSpine_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (firstSpine hn i).val = i.val * (n * 2) := by
  exact GalledMinors.firstSpine_val hn i

theorem branch_spine_iff {n : ℕ} (hn : 0 < n) (i : Fin n) (k : Fin (slots n)) :
    .spine k ∈ branch i ↔ i.val * (n * 2) ≤ k.val ∧ k.val < i.val * (n * 2) + n * 2 := by
  exact GalledMinors.branch_spine_iff hn i k

theorem firstSpine_mem {n : ℕ} (hn : 0 < n) (i : Fin n) :
    .spine (firstSpine hn i) ∈ branch i := by
  exact GalledMinors.firstSpine_mem hn i

theorem serial_spine_mem {n : ℕ} (p : Incidence n) :
    .spine (serial n p) ∈ branch p.1 := by
  exact GalledMinors.serial_spine_mem p

theorem from_first_spine {n : ℕ} (hn : 0 < n) (i : Fin n) (k : Fin (slots n))
    (hk : .spine k ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.spine k) := by
  exact GalledMinors.from_first_spine hn i k hk

theorem from_first_to_port {n : ℕ} (hn : 0 < n) (i : Fin n) (p : Incidence n) (hp : p.1 = i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.port p) := by
  exact GalledMinors.from_first_to_port hn i p hp

theorem from_first_to_member {n : ℕ} (hn : 0 < n) (i : Fin n) (v : Vertex n)
    (hv : v ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) v := by
  exact GalledMinors.from_first_to_member hn i v hv

theorem branch_connected {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ConnectedWithin (Undirected Arc) (branch i) := by
  exact GalledMinors.branch_connected hn i

theorem branches_disjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Disjoint (branch i) (branch j) := by
  exact GalledMinors.branches_disjoint i j hij

theorem branches_touch {n : ℕ} (i j : Fin n) :
    ∃ u ∈ branch i, ∃ v ∈ branch j, Undirected Arc u v := by
  exact GalledMinors.branches_touch i j

theorem moral_of_undirected {n : ℕ} {u v : Vertex n} (h : Undirected Arc u v) : Moral Arc u v := by
  exact GalledMinors.moral_of_undirected h

theorem arbitrary_clique_minors (n : ℕ) (hn : 0 < n) :
    BinaryNetwork (@Arc n) (root n hn) ∧ TreeChild (@Arc n) ∧ Temporal (@Arc n) ∧
    ContemporaneousTemporal (@Arc n) ∧ Galled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    Nonempty (CliqueMinor (Undirected (@Arc n)) n) ∧
    Nonempty (CliqueMinor (Moral (@Arc n)) n) := by
  exact GalledMinors.arbitrary_clique_minors n hn

theorem witness_width (n : ℕ) (hn : 0 < n) :
    BlobGalled (@Arc n) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    n - 1 ≤ treewidth (Moral (@Arc n)) ∧ n - 1 ≤ treewidth (Undirected (@Arc n)) := by
  exact GalledMinors.witness_width n hn

theorem unbounded (k : ℕ) :
    let n := k+2
    BinaryNetwork (@Arc n) (root n (Nat.succ_pos (k+1))) ∧
    TreeChild (@Arc n) ∧ ContemporaneousTemporal (@Arc n) ∧
    Galled (@Arc n) ∧ BlobGalled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    (∀ r s, Hybrid (@Arc n) r → Hybrid (@Arc n) s → ¬ Relation.TransGen Arc r s) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    k < treewidth (Moral (@Arc n)) := by
  exact GalledMinors.unbounded k

theorem fan_bud {n : ℕ} (x : Fan n) (j : Option (Fin n)) :
    fanArc x (.bud j) ↔ x = support j := by
  exact GalledMinors.fan_bud x j

theorem fan_root {n : ℕ} (x : Fan n) : ¬ fanArc x .source := by
  exact GalledMinors.fan_root x

theorem fan_arm {n : ℕ} (x : Fan n) (i : Fin n) :
    fanArc x (.arm i) ↔ x = .source := by
  exact GalledMinors.fan_arm x i

theorem fan_hybrid {n : ℕ} (x : Fan n) :
    fanArc x .merge ↔ ∃ i, x = .arm i := by
  exact GalledMinors.fan_hybrid x

theorem fan_parent_count (n : ℕ) :
    (∀ x : Fan n, x ∈ fanParents n ↔ fanArc x .merge) ∧ (fanParents n).card = n := by
  exact GalledMinors.fan_parent_count n

theorem fan_multiple (n : ℕ) (hn : 2 ≤ n) (v : Fan n) :
    Multiple fanArc v ↔ v = .merge := by
  exact GalledMinors.fan_multiple n hn v

theorem fan_children (n : ℕ) :
    (∀ v : Fan n, fanArc .source v ↔ ∃ i, v = .arm i) ∧
    (∀ i (v : Fan n), fanArc (.arm i) v ↔ v = .merge ∨ v = .bud (some i)) ∧
    (∀ v : Fan n, fanArc .merge v ↔ v = .bud none) ∧
    (∀ j : Option (Fin n), Leaf fanArc (.bud j)) := by
  exact GalledMinors.fan_children n

theorem fan_rank (n : ℕ) (x y : Fan n) (h : fanArc x y) : fanRank x < fanRank y := by
  exact GalledMinors.fan_rank n x y h

theorem fan_structure (n : ℕ) (hn : 2 ≤ n) :
    (∀ v : Fan n, ¬Relation.TransGen fanArc v v) ∧
    (∀ v : Fan n, Relation.ReflTransGen fanArc .source v) ∧
    (∀ v : Fan n, ¬Leaf fanArc v → ∃ w, fanArc v w ∧ ¬Multiple fanArc w) ∧
    (∀ v : Fan n, Leaf fanArc v → fanTime v = 2) ∧
    (∀ x y : Fan n, fanArc x y → (Multiple fanArc y → fanTime x = fanTime y) ∧
      (¬ Multiple fanArc y → fanTime x < fanTime y)) ∧
    (∀ r s : Fan n, Multiple fanArc r → Multiple fanArc s → ¬Relation.TransGen fanArc r s) := by
  exact GalledMinors.fan_structure n hn

theorem append_ready {V : Type} (t : Bags V) (k : ℕ) (h : Ready t k)
    (a b : Finset V) (ha : occurs t a) (hs : b.card ≤ k+1)
    (hc : ∀ x, x ∈ b → hit t (fun z => x ∈ z) → x ∈ a) :
    Ready (.splice t (.tip b) a b) k := by
  exact GalledMinors.append_ready t k h a b ha hs hc

theorem arm_bags (n : ℕ) (S : Finset (Fin n)) :
    ∃ t : Bags (Fan n), Ready t 2 ∧ occurs t {.source,.merge} ∧
    (∀ i ∈ S, occurs t {.source,.merge,.arm i}) ∧
    (∀ i ∉ S, ¬hit t (fun b => Fan.arm i ∈ b)) ∧
    ∀ j b, occurs t b → Fan.bud j ∉ b := by
  exact GalledMinors.arm_bags n S

theorem fan_underlying_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t 2 False := by
  exact GalledMinors.fan_underlying_frame n

theorem fan_moral_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t n True := by
  exact GalledMinors.fan_moral_frame n

theorem fan_support {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (moral : Prop)
    (h : fanFrame t k moral) (j : Option (Fin n)) : hit t (fun b => support j ∈ b) := by
  exact GalledMinors.fan_support hn t k moral h j

theorem fan_extend {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (S : Finset (Option (Fin n))) :
    ∃ u, Ready u k ∧ (∀ b, occurs t b → occurs u b) ∧
      (∀ j ∈ S, pairBag u (support j) (.bud j)) ∧
      ∀ j ∉ S, ¬hit u (fun b => Fan.bud j ∈ b) := by
  exact GalledMinors.fan_extend hn t k hk moral h S

theorem frame_width {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (R : Fan n → Fan n → Prop)
    (hR : ∀ x y, R x y → Undirected fanArc x y ∨
      (moral ∧ ∃ i j, x = .arm i ∧ y = .arm j)) : Width R k := by
  exact GalledMinors.frame_width hn t k hk moral h R hR

theorem fan_upper (n : ℕ) (hn : 2 ≤ n) :
    Width (Undirected (@fanArc n)) 2 ∧ Width (Moral (@fanArc n)) n := by
  exact GalledMinors.fan_upper n hn

theorem fan_lower (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ treewidth (Undirected (@fanArc n)) ∧ n ≤ treewidth (Moral (@fanArc n)) := by
  exact GalledMinors.fan_lower n hn

theorem fan_widths (n : ℕ) (hn : 2 ≤ n) :
    treewidth (Undirected (@fanArc n)) = 2 ∧ treewidth (Moral (@fanArc n)) = n := by
  exact GalledMinors.fan_widths n hn

end GalledMinorsChallenge
