module

public import SwitchingPruning.Main

@[expose] public section
namespace SwitchingPruningChallenge
open SwitchingPruning

variable {n m : ℕ} (G : CubicGraph n m)

theorem Walk_trans {V : Type*} {E : V → V → Prop} {u v w : V}
    (h : Walk E u v) (k : Walk E v w) : Walk E u w := by
  exact SwitchingPruning.Walk.trans h k

theorem Walk_mono {V : Type*} {E F : V → V → Prop}
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) : Walk F u v := by
  exact SwitchingPruning.Walk.mono hEF h

theorem Walk_last {V : Type*} {E : V → V → Prop} {u v : V}
    (h : Walk E u v) : u ≠ v → ∃ w, Walk E u w ∧ E w v := by
  exact SwitchingPruning.Walk.last h

theorem Walk_avoid {V : Type*} {E F : V → V → Prop} (S : Set V)
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) :
    (∀ z ∈ S, ¬Walk E z v) → Walk (AvoidArc F S) u v := by
  exact SwitchingPruning.Walk.avoid S hEF h

theorem switching_arc_subgraph {V : Type*} {N : RankedNetwork V}
    (p : Switching N) {u v : V} (h : p.arc u v) : N.arc u v := by
  exact SwitchingPruning.switching_arc_subgraph p h

theorem switching_root_walk {V : Type*} {N : RankedNetwork V}
    (p : Switching N) (v : V) : Walk p.arc N.root v := by
  exact SwitchingPruning.switching_root_walk p v

theorem reachable_predecessor {V : Type*} {N : RankedNetwork V} {S : Set V}
    {v : V} (h : ReachAvoid N S v) (hv : v ≠ N.root) :
    ∃ u, N.arc u v ∧ ReachAvoid N S u := by
  exact SwitchingPruning.reachable_predecessor h hv

theorem reachable_implies_prunable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (h : LeavesReachable N L S) :
    ∃ p : Switching N, Prunes p.arc L S := by
  exact SwitchingPruning.reachable_implies_prunable N L S h

theorem prunable_implies_reachable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) (p : Switching N) (h : Prunes p.arc L S) :
    LeavesReachable N L S := by
  exact SwitchingPruning.prunable_implies_reachable N L S hL p h

theorem simultaneous_pruning_iff {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) :
    (∃ p : Switching N, Prunes p.arc L S) ↔ LeavesReachable N L S := by
  exact SwitchingPruning.simultaneous_pruning_iff N L S hL

theorem unavoidable_vertex_iff {V : Type*} (N : RankedNetwork V)
    (L : Set V) (hL : L.Nonempty) (v : V) :
    (∀ p : Switching N, Live p.arc L v) ↔ ¬LeavesReachable N L {v} := by
  exact SwitchingPruning.unavoidable_vertex_iff N L hL v

theorem walk_order {V : Type*} {N : RankedNetwork V} {u v : V} (h : Walk N.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  exact SwitchingPruning.walk_order h

theorem arc_nonroot {V : Type*} {N : RankedNetwork V} {u v : V} (h : N.arc u v) :
    v ≠ N.root := by
  exact SwitchingPruning.arc_nonroot h

theorem respecting_switching {V : Type*} (N : RankedNetwork V) (D : V → V → Prop)
    (hD : ∀ u v, D u v → N.arc u v) : ∃ p : Switching N, Respects p D := by
  exact SwitchingPruning.respecting_switching N D hD

theorem respecting_active {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (hL : Reaches N L D) (p : Switching N) (hp : Respects p D)
    (u v : V) (h : Active p L u v) : D u v := by
  exact SwitchingPruning.respecting_active L D hL p hp u v h

theorem active_implies_reaches {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (p : Switching N)
    (h : ∀ u v, Active p L u v → D u v) : Reaches N L D := by
  exact SwitchingPruning.active_implies_reaches L D p h

theorem allowed_iff {V : Type*} (N : RankedNetwork V) (L : Set V)
    (D : V → V → Prop) (hD : ∀ u v, D u v → N.arc u v) :
    Reaches N L D ↔ ∃ p : Switching N, ∀ u v, Active p L u v → D u v := by
  exact SwitchingPruning.allowed_iff N L D hD

theorem active_extension {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (p : Switching N) (hp : Respects p D) (hv : Live p.arc L v) :
    ∃ q : Switching N, Respects q D ∧ Active q L u v := by
  exact SwitchingPruning.active_extension hD hu he p hp hv

theorem active_possible {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (hv : Live D L v) : ∃ p : Switching N, Respects p D ∧ Active p L u v := by
  exact SwitchingPruning.active_possible hD hu he hv

theorem keep_iff {V : Type*} (N : RankedNetwork V) (L : Set V) (u v : V) :
    Reaches N L (Keep N u v) ↔ ∃ p : Switching N, ¬Other p L u v := by
  exact SwitchingPruning.keep_iff N L u v

theorem keep_prefix {V : Type*} (N : RankedNetwork V) (u v : V) :
    Walk (Keep N u v) N.root u := by
  exact SwitchingPruning.keep_prefix N u v

theorem keep_suffix {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) : Live (Keep N u v) L v := by
  exact SwitchingPruning.keep_suffix he hv

theorem unary_iff {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    Reaches N L (Keep N u v) ↔
      ∃ p : Switching N, Active p L u v ∧ ¬Other p L u v := by
  exact SwitchingPruning.unary_iff he hv

theorem flag_le_charge {V : Type*} {N : RankedNetwork V} (L : Set V)
    (p : Switching N) (u v : V) : flag N L u v ≤ charge p L u v := by
  exact SwitchingPruning.flag_le_charge L p u v

theorem flag_sharp {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    IsLeast {k | ∃ p : Switching N, Active p L u v ∧ charge p L u v = k}
      (flag N L u v) := by
  exact SwitchingPruning.flag_sharp he hv

theorem retained_on_arc {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (hs : Sinks N L) (p : Switching N) (h : Active p L u v) :
    Retained p L u ↔ Other p L u v := by
  exact SwitchingPruning.retained_on_arc hs p h

theorem reaches_taxon {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (u : V) : Live N.arc L u := by
  exact SwitchingPruning.reaches_taxon n hn hL u

theorem removal_iff {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (hs : Sinks N L) (u : V) (hu : u ∉ L) :
    (∃ p : Switching N, ¬Retained p L u) ↔
      ∃ v, N.arc u v ∧ flag N L u v = 0 := by
  exact SwitchingPruning.removal_iff n hn hL hs u hu

theorem sibling_flag {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ∀ p : Switching N, Live p.arc L w := by
  exact SwitchingPruning.sibling_flag hw hne hb

theorem tree_child_live {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n)
    (hc : ∀ u, u ∉ L → ∃ v, N.arc u v ∧ ∀ a, N.arc a v → a = u)
    (p : Switching N) (u : V) : Live p.arc L u := by
  exact SwitchingPruning.tree_child_live n hn hc p u

theorem sibling_visibility {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hL : L.Nonempty) (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ¬LeavesReachable N L {w} := by
  exact SwitchingPruning.sibling_visibility hL hw hne hb

theorem route_walk {V : Type*} {E : V → V → Prop} {u w : V} {xs : List V}
    (h : Route E u xs w) : Walk E u w := by
  exact SwitchingPruning.route_walk h

theorem route_mono {V : Type*} {E D : V → V → Prop}
    {u w : V} {xs : List V} (h : Route E u xs w)
    (hp : ∀ a b, (a, b) ∈ Pairs u xs → E a b → D a b) : Route D u xs w := by
  exact SwitchingPruning.route_mono h hp

theorem route_of_walk {V : Type*} {E : V → V → Prop} {u w : V}
    (h : Walk E u w) : ∃ xs, Route E u xs w := by
  exact SwitchingPruning.route_of_walk h

theorem selected_order {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : Walk p.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  exact SwitchingPruning.selected_order h

theorem selected_no_return {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : p.arc u v) : ¬Walk p.arc v u := by
  exact SwitchingPruning.selected_no_return h

theorem compare_ancestors {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} (ha : Walk p.arc u w) (hb : Walk p.arc v w)
    (h : N.rank u ≤ N.rank v) : Walk p.arc u v := by
  exact SwitchingPruning.compare_ancestors ha hb h

theorem first_match {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w z : V} (hv : p.arc u v) (hw : p.arc u w)
    (ha : Walk p.arc v z) (hb : Walk p.arc w z) : v = w := by
  exact SwitchingPruning.first_match hv hw ha hb

theorem selected_unique {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} {xs ys : List V} (hx : Route p.arc u xs v) (hy : Route p.arc u ys v) :
    xs = ys := by
  exact SwitchingPruning.selected_unique hx hy

theorem split_iff_lca {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} {xs ys : List V} (ha : Route p.arc u xs v) (hb : Route p.arc u ys w) :
    Split xs.head? ys.head? ↔ LCA p u v w := by
  exact SwitchingPruning.split_iff_lca ha hb

theorem split_exists {V : Type*} {E : V → V → Prop} {u v w : V}
    {xs ys : List V} (ha : Route E u xs v) (hb : Route E u ys w) :
    ∃ a as bs, Route E a as v ∧ Route E a bs w ∧ Split as.head? bs.head? := by
  exact SwitchingPruning.split_exists ha hb

theorem trace_exists {V : Type*} {N : RankedNetwork V} (p : Switching N) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal p.arc := by
  exact SwitchingPruning.trace_exists p g

theorem trace_unique {V : Type*} {N : RankedNetwork V} {p : Switching N} {s t : Trace V}
    (hs : s.legal p.arc) (ht : t.legal p.arc) (he : s.gene = t.gene) : s = t := by
  exact SwitchingPruning.trace_unique hs ht he

theorem trace_mono {V : Type*} {E D : V → V → Prop} {t : Trace V}
    (ht : t.legal E) (hp : ∀ a b, E a b → D a b) : t.legal D := by
  exact SwitchingPruning.trace_mono ht hp

theorem route_live {V : Type*} {E : V → V → Prop} {L : Set V} {u v : V} {xs : List V}
    (h : Route E u xs v) (hl : Live E L v) : Live E L u := by
  exact SwitchingPruning.route_live h hl

theorem trace_retained {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal p.arc) (hl : t.gene.labels L) :
    Live p.arc L t.top ∧ Retained p L t.top := by
  exact SwitchingPruning.trace_retained ht hl

theorem transit_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    1 + transit (charge p L) u xs = compressed p L (u :: xs) := by
  exact SwitchingPruning.transit_compressed hs h hl hr

theorem fee_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    fee (charge p L) xs = compressed p L xs := by
  exact SwitchingPruning.fee_compressed hs h hl hr

theorem display_cost {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.display p L = t.cost (charge p L) := by
  exact SwitchingPruning.display_cost hs ht hl

theorem transit_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    transit c a xs ≤ transit d a xs ∧
    (transit c a xs = transit d a xs ↔ ∀ u v, (u, v) ∈ Pairs a xs → c u v = d u v) := by
  exact SwitchingPruning.transit_comparison c d h a xs

theorem fee_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    fee c xs ≤ fee d xs ∧
    (fee c xs = fee d xs ↔ ∀ u v, (u, v) ∈ (Pairs a xs).tail → c u v = d u v) := by
  exact SwitchingPruning.fee_comparison c d h a xs

theorem cost_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (t : Trace V) :
    t.cost c ≤ t.cost d ∧
    (t.cost c = t.cost d ↔ ∀ u v, (u, v) ∈ t.inside → c u v = d u v) := by
  exact SwitchingPruning.cost_comparison c d h t

theorem switching_bound {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.budget N L ≤ t.dc p L ∧
    (t.budget N L = t.dc p L ↔ ∀ u v, (u, v) ∈ t.inside →
      flag N L u v = 0 → ¬Other p L u v) := by
  exact SwitchingPruning.switching_bound hs ht hl

theorem route_used {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (h : Route E u xs v) : ∀ a b, (a, b) ∈ Pairs u xs → E a b := by
  exact SwitchingPruning.route_used h

theorem trace_used {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E) :
    ∀ a b, (a, b) ∈ t.used → E a b := by
  exact SwitchingPruning.trace_used ht

theorem forced_route {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {u v : V} {xs : List V} (h : Route N.arc u xs v) (hl : Live p.arc L v)
    (hf : ∀ a b, (a, b) ∈ Pairs u xs → ∀ c, Active p L c b → a = c) :
    Route p.arc u xs v := by
  exact SwitchingPruning.forced_route h hl hf

theorem forced_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal N.arc) (hl : t.gene.labels L)
    (hf : ∀ a b, (a, b) ∈ t.used → ∀ c, Active p L c b → a = c) :
    t.legal p.arc := by
  exact SwitchingPruning.forced_trace ht hl hf

theorem exact_certificate {V : Type*} {N : RankedNetwork V} {L : Set V} {t : Trace V}
    (hs : Sinks N L) (ht : t.legal N.arc) (hl : t.gene.labels L) :
    Reaches N L (t.tightArc N L) ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  exact SwitchingPruning.exact_certificate hs ht hl

theorem optimum_attained {P : ℕ → Prop} {n : ℕ} (h : optimum P = some n) :
    P n ∧ ∀ k, P k → n ≤ k := by
  exact SwitchingPruning.optimum_attained h

theorem optimum_le {P : ℕ → Prop} {n : ℕ} (h : P n) :
    ∃ k, optimum P = some k ∧ k ≤ n := by
  exact SwitchingPruning.optimum_le h

theorem finite_min {P : ℕ → Prop} {xs : List ℕ}
    (sound : ∀ k ∈ xs, P k) (sufficient : ∀ n, P n → ∃ k ∈ xs, k ≤ n) :
    xs.min? = optimum P := by
  exact SwitchingPruning.finite_min sound sufficient

theorem tip_value {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ) (x u : V) :
    (if x = u then some 0 else none) = optimum (Exact E c (.tip x) u) := by
  exact SwitchingPruning.tip_value E c x u

theorem transit_step {V : Type*} (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V)
    (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V)
    (prev : V → Option ℕ) (hp : ∀ v, E u v → prev v = optimum (Down E c g v)) :
    belowStep children c (semantic E c g).here u prev = optimum (Down E c g u) := by
  exact SwitchingPruning.transit_step E c g children adj u prev hp

theorem advance_sound {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {k : ℕ} (hx : x ∈ moves children u)
    (hk : advance (semantic E c g) u x = some k) : Via E c g u x k := by
  exact SwitchingPruning.advance_sound adj hx hk

theorem advance_complete {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {n : ℕ} (h : Via E c g u x n) :
    x ∈ moves children u ∧ ∃ k, advance (semantic E c g) u x = some k ∧ k ≤ n := by
  exact SwitchingPruning.advance_complete adj h

theorem fork_step {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ)
    (g h : Gene V) (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V) :
    forkStep children (semantic E c g) (semantic E c h) u = optimum (Exact E c (.fork g h) u) := by
  exact SwitchingPruning.fork_step E c g h children adj u

theorem sweep_spec {V A : Type*} [DecidableEq V] (E : V → V → Prop)
    (init : A) (step : V → (V → A) → A) (f : V → A)
    (update : ∀ u prev, (∀ v, E u v → prev v = f v) → step u prev = f u)
    {order : List V} (ho : Ordered E order) :
    ∀ u ∈ order, sweep init step order u = f u := by
  exact SwitchingPruning.sweep_spec E init step f update ho

theorem cache_spec {V A : Type*} [DecidableEq V] (init : A) (f : V → A) (order : List V) :
    ∀ u ∈ order, sweep init (fun v _ => f v) order u = f u := by
  exact SwitchingPruning.cache_spec init f order

theorem row_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order)
    {f : V → Option ℕ} (hf : ∀ u, f u = optimum (Exact E c g u)) :
    makeRow children c order f = semantic E c g := by
  exact SwitchingPruning.row_spec c g adj allV ho hf

theorem table_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    table children c order g = semantic E c g := by
  exact SwitchingPruning.table_spec c g adj allV ho

theorem value_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    value children c order g = optimum (Score E c g) := by
  exact SwitchingPruning.value_spec c g adj allV ho

theorem reachable_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (permit : V → V → Bool) (v : V) :
    reachable i permit v = true ↔ Walk (fun a b => N.arc a b ∧ permit a b = true) N.root v := by
  exact SwitchingPruning.reachable_correct hi permit v

theorem single_child_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) :
    singleChild i u v = flag N L u v := by
  exact SwitchingPruning.single_child_correct hi u v

theorem charges_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) (h : N.arc u v) :
    charges i u v = flag N L u v := by
  exact SwitchingPruning.charges_correct hi u v h

theorem transit_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    transit c u xs = transit d u xs := by
  exact SwitchingPruning.transit_agrees hr h

theorem fee_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    fee c xs = fee d xs := by
  exact SwitchingPruning.fee_agrees hr h

theorem cost_agrees {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E)
    {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    t.cost c = t.cost d := by
  exact SwitchingPruning.cost_agrees ht h

theorem run_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
      ∀ s : Trace V, s.gene = g → s.legal N.arc → t.budget N L ≤ s.budget N L := by
  exact SwitchingPruning.run_spec hi g

theorem lower_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    ∃ z : ℤ, run i g = some z ∧ ∀ p : Switching N,
      ∃! t : Trace V, t.gene = g ∧ t.legal p.arc ∧ z ≤ t.budget N L ∧ t.budget N L ≤ t.dc p L := by
  exact SwitchingPruning.lower_bound hi hs g hl

theorem tight_iff {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    (∃ p : Switching N, ∃ t : Trace V, t.gene = g ∧ t.legal p.arc ∧ run i g = some (t.dc p L)) ↔
      ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
        Reaches N L (t.tightArc N L) := by
  exact SwitchingPruning.tight_iff hi hs g hl

theorem inside_used {V : Type*} (t : Trace V) : t.inside ⊆ t.used := by
  exact SwitchingPruning.inside_used t

theorem accept_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) {t : Trace V} (ht : t.legal N.arc) :
    (fun a b => N.arc a b ∧ accept (charges i) t a b = true) = t.tightArc N L := by
  exact SwitchingPruning.accept_spec hi ht

theorem certify_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) {t : Trace V} (ht : t.legal N.arc)
    (hl : t.gene.labels L) : certify i t = true ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  exact SwitchingPruning.certify_spec hi hs ht hl

theorem supported_walk {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {a b : V} (h : Walk p.arc a b) (hl : Live p.arc L b) : Walk (Active p L) a b := by
  exact SwitchingPruning.supported_walk h hl

theorem active_span {V : Type*} {N : RankedNetwork V} (p : Switching N) (L : Set V) :
    Span N L N.root (Active p L) := by
  exact SwitchingPruning.active_span p L

theorem select_span {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ p : Switching N, ∀ u v, D u v → p.arc u v := by
  exact SwitchingPruning.select_span h

theorem extra_above {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hs : ∀ u v, D u v → p.arc u v)
    {u v : V} (ha : Active p L u v) (he : ¬D u v) : Walk p.arc v r := by
  exact SwitchingPruning.extra_above h hs ha he

theorem span_switching {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hL : Sinks N L) :
    ∃ p : Switching N, (∀ u v, D u v → Active p L u v) ∧
      ∀ u v, Active p L u v → ¬D u v → Walk p.arc v r ∧ ¬Retained p L u := by
  exact SwitchingPruning.span_switching h hL

theorem span_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {r : V}
    {D : V → V → Prop} (h : Span N L r D) (g : Gene V) (hl : g.labels L) :
    ∃ t : Trace V, t.gene = g ∧ t.legal D ∧ Walk D r t.top := by
  exact SwitchingPruning.span_trace h g hl

theorem span_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L)
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ z : ℤ, run i g = some z ∧ ∃! t : Trace V, t.gene = g ∧ t.legal D ∧
      z ≤ (t.cost (fun u v => bit (∃ w, w ≠ v ∧ D u w)) : ℤ) - g.edges := by
  exact SwitchingPruning.span_bound hi hs g hl h

theorem endpointSlot_spec (e : Fin m) (b : Bool) :
    G.port (endpoint G e b) (endpointSlot G e b) = e := by
  exact SwitchingPruning.endpointSlot_spec G e b

theorem port_arc (v : Fin n) (j : Fin 3) :
    Arc G (portParent v j) (.retic (G.port v j)) := by
  exact SwitchingPruning.port_arc G v j

theorem incidenceParent_arc (e : Fin m) (b : Bool) :
    Arc G (incidenceParent G e b) (.retic e) := by
  exact SwitchingPruning.incidenceParent_arc G e b

theorem vertexTag_portParent (v : Fin n) (j : Fin 3) :
    vertexTag (portParent (m := m) v j) = some v := by
  exact SwitchingPruning.vertexTag_portParent v j

theorem vertexTag_incidenceParent (e : Fin m) (b : Bool) :
    vertexTag (incidenceParent G e b) = some (endpoint G e b) := by
  exact SwitchingPruning.vertexTag_incidenceParent G e b

theorem incidenceParents_ne (e : Fin m) :
    incidenceParent G e false ≠ incidenceParent G e true := by
  exact SwitchingPruning.incidenceParents_ne G e

theorem portParent_eq_incidenceParent (v : Fin n) (j : Fin 3) (e : Fin m) (b : Bool)
    (hj : G.port v j = e) (hv : endpoint G e b = v) :
    portParent v j = incidenceParent G e b := by
  exact SwitchingPruning.portParent_eq_incidenceParent G v j e b hj hv

theorem arc_retic_ports (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔ ∃ v j, u = portParent v j ∧ G.port v j = e := by
  exact SwitchingPruning.arc_retic_ports G u e

theorem arc_retic_iff (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔
      u = incidenceParent G e false ∨ u = incidenceParent G e true := by
  exact SwitchingPruning.arc_retic_iff G u e

theorem no_arc_to_root (hn : 2 ≤ n) (u : Node n m) : ¬Arc G u (rootNode hn) := by
  exact SwitchingPruning.no_arc_to_root G hn u

theorem arc_mark_parent (hn : 2 ≤ n) (u : Node n m) (v : Fin n) :
    Arc G u (.mark v) ↔ u = .spine (spineParent hn v) := by
  exact SwitchingPruning.arc_mark_parent G hn u v

theorem arc_branch_parent (u : Node n m) (v : Fin n) :
    Arc G u (.branch v) ↔ u = .mark v := by
  exact SwitchingPruning.arc_branch_parent G u v

theorem arc_leaf_parent (u : Node n m) (e : Fin m) :
    Arc G u (.leaf e) ↔ u = .retic e := by
  exact SwitchingPruning.arc_leaf_parent G u e

theorem arc_spine_parent (u : Node n m) (i : Fin (n - 1)) (hi : 0 < i.val) :
    Arc G u (.spine i) ↔ u = .spine ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  exact SwitchingPruning.arc_spine_parent G u i hi

theorem spine_outdegree (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (outNeighbors G (.spine i)).card = 2 := by
  exact SwitchingPruning.spine_outdegree G hn i

theorem constructed_binary (hn : 2 ≤ n) : BinaryShape G hn := by
  exact SwitchingPruning.constructed_binary G hn

theorem arc_increases (u v : Node n m) (h : Arc G u v) : nodeRank u < nodeRank v := by
  exact SwitchingPruning.arc_increases G u v h

theorem incoming_unique_nonretic (hn : 2 ≤ n) (v : Node n m)
    (hv : v ≠ rootNode hn) (hr : ∀ e, v ≠ .retic e) : ∃! u, Arc G u v := by
  exact SwitchingPruning.incoming_unique_nonretic G hn v hv hr

theorem reticulation_leaf_child (e : Fin m) (u : Node n m) :
    Arc G (.retic e) u ↔ u = .leaf e := by
  exact SwitchingPruning.reticulation_leaf_child G e u

theorem reticulation_visible (hn : 2 ≤ n) (e : Fin m) :
    ¬Walk (AvoidArc (Arc G) {Node.retic e}) (rootNode hn) (.leaf e) := by
  exact SwitchingPruning.reticulation_visible G hn e

theorem tag_portParent (f : Fin m → Bool) (v : Fin n) (j : Fin 3) :
    tag G f (portParent v j) = some v := by
  exact SwitchingPruning.tag_portParent G f v j

theorem tag_incidenceParent (f : Fin m → Bool) (e : Fin m) (b : Bool) :
    tag G f (incidenceParent G e b) = some (endpoint G e b) := by
  exact SwitchingPruning.tag_incidenceParent G f e b

theorem selected_retic_iff (f : Fin m → Bool) (u : Node n m) (e : Fin m) :
    SelectedArc G f u (.retic e) ↔ u = incidenceParent G e (f e) := by
  exact SwitchingPruning.selected_retic_iff G f u e

theorem selected_nonretic_iff (f : Fin m → Bool) (u v : Node n m)
    (hr : ∀ e, v ≠ .retic e) : SelectedArc G f u v ↔ Arc G u v := by
  exact SwitchingPruning.selected_nonretic_iff G f u v hr

theorem selected_is_switching (hn : 2 ≤ n) (f : Fin m → Bool) :
    IsSwitching G hn (SelectedArc G f) := by
  exact SwitchingPruning.selected_is_switching G hn f

theorem all_switchings (hn : 2 ≤ n) (E : Node n m → Node n m → Prop) :
    IsSwitching G hn E ↔ ∃ f : Fin m → Bool, E = SelectedArc G f := by
  exact SwitchingPruning.all_switchings G hn E

theorem switching_root_connected (hn : 2 ≤ n) (E : Node n m → Node n m → Prop)
    (hE : IsSwitching G hn E) (v : Node n m) : Walk E (rootNode hn) v := by
  exact SwitchingPruning.switching_root_connected G hn E hE v

theorem constructed_root_connected (hn : 2 ≤ n) (v : Node n m) :
    Walk (Arc G) (rootNode hn) v := by
  exact SwitchingPruning.constructed_root_connected G hn v

theorem selected_preserves_tag (f : Fin m → Bool) (a : Fin n) (u v : Node n m)
    (h : SelectedArc G f u v) (hu : tag G f u = some a) : tag G f v = some a := by
  exact SwitchingPruning.selected_preserves_tag G f a u v h hu

theorem walk_preserves_tag (f : Fin m → Bool) (a : Fin n) {u v : Node n m}
    (h : Walk (SelectedArc G f) u v) : tag G f u = some a → tag G f v = some a := by
  exact SwitchingPruning.walk_preserves_tag G f a h

theorem owner_incident (f : Fin m → Bool) (e : Fin m) :
    G.tail e = owner G f e ∨ G.head e = owner G f e := by
  exact SwitchingPruning.owner_incident G f e

theorem mark_reaches_leaf (f : Fin m → Bool) (v : Fin n) (e : Fin m) :
    Walk (SelectedArc G f) (.mark v) (.leaf e) ↔ owner G f e = v := by
  exact SwitchingPruning.mark_reaches_leaf G f v e

theorem mark_live_iff (f : Fin m → Bool) (v : Fin n) :
    Live (SelectedArc G f) (taxonLeaves n m) (.mark v) ↔ ∃ e, owner G f e = v := by
  exact SwitchingPruning.mark_live_iff G f v

theorem survivors_eq_used (f : Fin m → Bool) : survivors G f = used G f := by
  exact SwitchingPruning.survivors_eq_used G f

theorem survivors_cover (f : Fin m → Bool) : Cover G (survivors G f) := by
  exact SwitchingPruning.survivors_cover G f

theorem cover_lifts (C : Finset (Fin n)) (hC : Cover G C) :
    ∃ f : Fin m → Bool, survivors G f ⊆ C := by
  exact SwitchingPruning.cover_lifts G C hC

theorem pruned_independent (f : Fin m → Bool) : Independent G (prunedMarks G f) := by
  exact SwitchingPruning.pruned_independent G f

theorem complement_cover (I : Finset (Fin n)) (hI : Independent G I) :
    Cover G (Finset.univ \ I) := by
  exact SwitchingPruning.complement_cover G I hI

theorem independent_lifts (I : Finset (Fin n)) (hI : Independent G I) :
    ∃ f : Fin m → Bool, I ⊆ prunedMarks G f := by
  exact SwitchingPruning.independent_lifts G I hI

theorem prunes_marked_iff (f : Fin m → Bool) (I : Finset (Fin n)) :
    Prunes (SelectedArc G f) (taxonLeaves n m) (markedSet I) ↔ I ⊆ prunedMarks G f := by
  exact SwitchingPruning.prunes_marked_iff G f I

theorem marked_joint_pruning_iff (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet I)) ↔ Independent G I := by
  exact SwitchingPruning.marked_joint_pruning_iff G hn I

theorem each_mark_prunable (hn : 2 ≤ n) (v : Fin n) :
    ∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet {v}) := by
  exact SwitchingPruning.each_mark_prunable G hn v

theorem adjacent_marks_not_jointly_prunable (hn : 2 ≤ n) (e : Fin m) :
    ¬∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m)
        (markedSet {G.tail e, G.head e}) := by
  exact SwitchingPruning.adjacent_marks_not_jointly_prunable G hn e

theorem weight_mono {n : ℕ} (w : Fin n → ℕ) {A B : Finset (Fin n)} (h : A ⊆ B) :
    weight w A ≤ weight w B := by
  exact SwitchingPruning.weight_mono w h

theorem weight_unit {n : ℕ} (C : Finset (Fin n)) : weight (fun _ => 1) C = C.card := by
  exact SwitchingPruning.weight_unit C

theorem survival_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    SurvivalFeasible G w k ↔ CoverFeasible G w k := by
  exact SwitchingPruning.survival_budget_iff G w k

theorem pruning_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    PruningFeasible G w k ↔ IndependentFeasible G w k := by
  exact SwitchingPruning.pruning_budget_iff G w k

theorem minimum_survival_eq_cover (w : Fin n → ℕ) (k : ℕ) :
    IsLeast {q | ∃ f : Fin m → Bool, weight w (survivors G f) = q} k ↔
      IsLeast {q | ∃ C : Finset (Fin n), Cover G C ∧ weight w C = q} k := by
  exact SwitchingPruning.minimum_survival_eq_cover G w k

theorem maximum_pruning_eq_independent (w : Fin n → ℕ) (k : ℕ) :
    IsGreatest {q | ∃ f : Fin m → Bool, weight w (prunedMarks G f) = q} k ↔
      IsGreatest {q | ∃ I : Finset (Fin n), Independent G I ∧ weight w I = q} k := by
  exact SwitchingPruning.maximum_pruning_eq_independent G w k

theorem survival_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * weight w (survivors G f) ≤ p * z) ↔
      ∃ C : Finset (Fin n), Cover G C ∧ q * weight w C ≤ p * z := by
  exact SwitchingPruning.survival_ratio_transfer G w p q z

theorem pruning_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * z ≤ p * weight w (prunedMarks G f)) ↔
      ∃ I : Finset (Fin n), Independent G I ∧ q * z ≤ p * weight w I := by
  exact SwitchingPruning.pruning_ratio_transfer G w p q z

end SwitchingPruningChallenge
