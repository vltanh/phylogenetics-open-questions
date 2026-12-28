module

public import SwitchingPruning.DPDefs

@[expose] public section
namespace SwitchingPruningChallenge
open SwitchingPruning

variable {n m : ℕ} (G : CubicGraph n m)

theorem Walk_trans {V : Type*} {E : V → V → Prop} {u v w : V}
    (h : Walk E u v) (k : Walk E v w) : Walk E u w := by
  sorry

theorem Walk_mono {V : Type*} {E F : V → V → Prop}
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) : Walk F u v := by
  sorry

theorem Walk_last {V : Type*} {E : V → V → Prop} {u v : V}
    (h : Walk E u v) : u ≠ v → ∃ w, Walk E u w ∧ E w v := by
  sorry

theorem Walk_avoid {V : Type*} {E F : V → V → Prop} (S : Set V)
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) :
    (∀ z ∈ S, ¬Walk E z v) → Walk (AvoidArc F S) u v := by
  sorry

theorem switching_arc_subgraph {V : Type*} {N : RankedNetwork V}
    (p : Switching N) {u v : V} (h : p.arc u v) : N.arc u v := by
  sorry

theorem switching_root_walk {V : Type*} {N : RankedNetwork V}
    (p : Switching N) (v : V) : Walk p.arc N.root v := by
  sorry

theorem reachable_predecessor {V : Type*} {N : RankedNetwork V} {S : Set V}
    {v : V} (h : ReachAvoid N S v) (hv : v ≠ N.root) :
    ∃ u, N.arc u v ∧ ReachAvoid N S u := by
  sorry

theorem reachable_implies_prunable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (h : LeavesReachable N L S) :
    ∃ p : Switching N, Prunes p.arc L S := by
  sorry

theorem prunable_implies_reachable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) (p : Switching N) (h : Prunes p.arc L S) :
    LeavesReachable N L S := by
  sorry

theorem simultaneous_pruning_iff {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) :
    (∃ p : Switching N, Prunes p.arc L S) ↔ LeavesReachable N L S := by
  sorry

theorem unavoidable_vertex_iff {V : Type*} (N : RankedNetwork V)
    (L : Set V) (hL : L.Nonempty) (v : V) :
    (∀ p : Switching N, Live p.arc L v) ↔ ¬LeavesReachable N L {v} := by
  sorry

theorem walk_order {V : Type*} {N : RankedNetwork V} {u v : V} (h : Walk N.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  sorry

theorem arc_nonroot {V : Type*} {N : RankedNetwork V} {u v : V} (h : N.arc u v) :
    v ≠ N.root := by
  sorry

theorem respecting_switching {V : Type*} (N : RankedNetwork V) (D : V → V → Prop)
    (hD : ∀ u v, D u v → N.arc u v) : ∃ p : Switching N, Respects p D := by
  sorry

theorem respecting_active {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (hL : Reaches N L D) (p : Switching N) (hp : Respects p D)
    (u v : V) (h : Active p L u v) : D u v := by
  sorry

theorem active_implies_reaches {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (p : Switching N)
    (h : ∀ u v, Active p L u v → D u v) : Reaches N L D := by
  sorry

theorem allowed_iff {V : Type*} (N : RankedNetwork V) (L : Set V)
    (D : V → V → Prop) (hD : ∀ u v, D u v → N.arc u v) :
    Reaches N L D ↔ ∃ p : Switching N, ∀ u v, Active p L u v → D u v := by
  sorry

theorem active_extension {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (p : Switching N) (hp : Respects p D) (hv : Live p.arc L v) :
    ∃ q : Switching N, Respects q D ∧ Active q L u v := by
  sorry

theorem active_possible {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (hv : Live D L v) : ∃ p : Switching N, Respects p D ∧ Active p L u v := by
  sorry

theorem keep_iff {V : Type*} (N : RankedNetwork V) (L : Set V) (u v : V) :
    Reaches N L (Keep N u v) ↔ ∃ p : Switching N, ¬Other p L u v := by
  sorry

theorem keep_prefix {V : Type*} (N : RankedNetwork V) (u v : V) :
    Walk (Keep N u v) N.root u := by
  sorry

theorem keep_suffix {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) : Live (Keep N u v) L v := by
  sorry

theorem unary_iff {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    Reaches N L (Keep N u v) ↔
      ∃ p : Switching N, Active p L u v ∧ ¬Other p L u v := by
  sorry

theorem flag_le_charge {V : Type*} {N : RankedNetwork V} (L : Set V)
    (p : Switching N) (u v : V) : flag N L u v ≤ charge p L u v := by
  sorry

theorem flag_sharp {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    IsLeast {k | ∃ p : Switching N, Active p L u v ∧ charge p L u v = k}
      (flag N L u v) := by
  sorry

theorem retained_on_arc {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (hs : Sinks N L) (p : Switching N) (h : Active p L u v) :
    Retained p L u ↔ Other p L u v := by
  sorry

theorem reaches_taxon {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (u : V) : Live N.arc L u := by
  sorry

theorem removal_iff {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (hs : Sinks N L) (u : V) (hu : u ∉ L) :
    (∃ p : Switching N, ¬Retained p L u) ↔
      ∃ v, N.arc u v ∧ flag N L u v = 0 := by
  sorry

theorem sibling_flag {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ∀ p : Switching N, Live p.arc L w := by
  sorry

theorem tree_child_live {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n)
    (hc : ∀ u, u ∉ L → ∃ v, N.arc u v ∧ ∀ a, N.arc a v → a = u)
    (p : Switching N) (u : V) : Live p.arc L u := by
  sorry

theorem sibling_visibility {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hL : L.Nonempty) (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ¬LeavesReachable N L {w} := by
  sorry

theorem route_walk {V : Type*} {E : V → V → Prop} {u w : V} {xs : List V}
    (h : Route E u xs w) : Walk E u w := by
  sorry

theorem route_mono {V : Type*} {E D : V → V → Prop}
    {u w : V} {xs : List V} (h : Route E u xs w)
    (hp : ∀ a b, (a, b) ∈ Pairs u xs → E a b → D a b) : Route D u xs w := by
  sorry

theorem route_of_walk {V : Type*} {E : V → V → Prop} {u w : V}
    (h : Walk E u w) : ∃ xs, Route E u xs w := by
  sorry

theorem selected_order {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : Walk p.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  sorry

theorem selected_no_return {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : p.arc u v) : ¬Walk p.arc v u := by
  sorry

theorem compare_ancestors {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} (ha : Walk p.arc u w) (hb : Walk p.arc v w)
    (h : N.rank u ≤ N.rank v) : Walk p.arc u v := by
  sorry

theorem first_match {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w z : V} (hv : p.arc u v) (hw : p.arc u w)
    (ha : Walk p.arc v z) (hb : Walk p.arc w z) : v = w := by
  sorry

theorem selected_unique {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} {xs ys : List V} (hx : Route p.arc u xs v) (hy : Route p.arc u ys v) :
    xs = ys := by
  sorry

theorem split_iff_lca {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} {xs ys : List V} (ha : Route p.arc u xs v) (hb : Route p.arc u ys w) :
    Split xs.head? ys.head? ↔ LCA p u v w := by
  sorry

theorem split_exists {V : Type*} {E : V → V → Prop} {u v w : V}
    {xs ys : List V} (ha : Route E u xs v) (hb : Route E u ys w) :
    ∃ a as bs, Route E a as v ∧ Route E a bs w ∧ Split as.head? bs.head? := by
  sorry

theorem trace_exists {V : Type*} {N : RankedNetwork V} (p : Switching N) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal p.arc := by
  sorry

theorem trace_unique {V : Type*} {N : RankedNetwork V} {p : Switching N} {s t : Trace V}
    (hs : s.legal p.arc) (ht : t.legal p.arc) (he : s.gene = t.gene) : s = t := by
  sorry

theorem trace_mono {V : Type*} {E D : V → V → Prop} {t : Trace V}
    (ht : t.legal E) (hp : ∀ a b, E a b → D a b) : t.legal D := by
  sorry

theorem route_live {V : Type*} {E : V → V → Prop} {L : Set V} {u v : V} {xs : List V}
    (h : Route E u xs v) (hl : Live E L v) : Live E L u := by
  sorry

theorem trace_retained {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal p.arc) (hl : t.gene.labels L) :
    Live p.arc L t.top ∧ Retained p L t.top := by
  sorry

theorem transit_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    1 + transit (charge p L) u xs = compressed p L (u :: xs) := by
  sorry

theorem fee_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    fee (charge p L) xs = compressed p L xs := by
  sorry

theorem display_cost {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.display p L = t.cost (charge p L) := by
  sorry

theorem transit_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    transit c a xs ≤ transit d a xs ∧
    (transit c a xs = transit d a xs ↔ ∀ u v, (u, v) ∈ Pairs a xs → c u v = d u v) := by
  sorry

theorem fee_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    fee c xs ≤ fee d xs ∧
    (fee c xs = fee d xs ↔ ∀ u v, (u, v) ∈ (Pairs a xs).tail → c u v = d u v) := by
  sorry

theorem cost_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (t : Trace V) :
    t.cost c ≤ t.cost d ∧
    (t.cost c = t.cost d ↔ ∀ u v, (u, v) ∈ t.inside → c u v = d u v) := by
  sorry

theorem switching_bound {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.budget N L ≤ t.dc p L ∧
    (t.budget N L = t.dc p L ↔ ∀ u v, (u, v) ∈ t.inside →
      flag N L u v = 0 → ¬Other p L u v) := by
  sorry

theorem route_used {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (h : Route E u xs v) : ∀ a b, (a, b) ∈ Pairs u xs → E a b := by
  sorry

theorem trace_used {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E) :
    ∀ a b, (a, b) ∈ t.used → E a b := by
  sorry

theorem forced_route {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {u v : V} {xs : List V} (h : Route N.arc u xs v) (hl : Live p.arc L v)
    (hf : ∀ a b, (a, b) ∈ Pairs u xs → ∀ c, Active p L c b → a = c) :
    Route p.arc u xs v := by
  sorry

theorem forced_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal N.arc) (hl : t.gene.labels L)
    (hf : ∀ a b, (a, b) ∈ t.used → ∀ c, Active p L c b → a = c) :
    t.legal p.arc := by
  sorry

theorem exact_certificate {V : Type*} {N : RankedNetwork V} {L : Set V} {t : Trace V}
    (hs : Sinks N L) (ht : t.legal N.arc) (hl : t.gene.labels L) :
    Reaches N L (t.tightArc N L) ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  sorry

theorem optimum_attained {P : ℕ → Prop} {n : ℕ} (h : optimum P = some n) :
    P n ∧ ∀ k, P k → n ≤ k := by
  sorry

theorem optimum_le {P : ℕ → Prop} {n : ℕ} (h : P n) :
    ∃ k, optimum P = some k ∧ k ≤ n := by
  sorry

theorem finite_min {P : ℕ → Prop} {xs : List ℕ}
    (sound : ∀ k ∈ xs, P k) (sufficient : ∀ n, P n → ∃ k ∈ xs, k ≤ n) :
    xs.min? = optimum P := by
  sorry

theorem tip_value {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ) (x u : V) :
    (if x = u then some 0 else none) = optimum (Exact E c (.tip x) u) := by
  sorry

theorem transit_step {V : Type*} (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V)
    (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V)
    (prev : V → Option ℕ) (hp : ∀ v, E u v → prev v = optimum (Down E c g v)) :
    belowStep children c (semantic E c g).here u prev = optimum (Down E c g u) := by
  sorry

theorem advance_sound {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {k : ℕ} (hx : x ∈ moves children u)
    (hk : advance (semantic E c g) u x = some k) : Via E c g u x k := by
  sorry

theorem advance_complete {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {n : ℕ} (h : Via E c g u x n) :
    x ∈ moves children u ∧ ∃ k, advance (semantic E c g) u x = some k ∧ k ≤ n := by
  sorry

theorem fork_step {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ)
    (g h : Gene V) (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V) :
    forkStep children (semantic E c g) (semantic E c h) u = optimum (Exact E c (.fork g h) u) := by
  sorry

theorem sweep_spec {V A : Type*} [DecidableEq V] (E : V → V → Prop)
    (init : A) (step : V → (V → A) → A) (f : V → A)
    (update : ∀ u prev, (∀ v, E u v → prev v = f v) → step u prev = f u)
    {order : List V} (ho : Ordered E order) :
    ∀ u ∈ order, sweep init step order u = f u := by
  sorry

theorem cache_spec {V A : Type*} [DecidableEq V] (init : A) (f : V → A) (order : List V) :
    ∀ u ∈ order, sweep init (fun v _ => f v) order u = f u := by
  sorry

theorem row_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order)
    {f : V → Option ℕ} (hf : ∀ u, f u = optimum (Exact E c g u)) :
    makeRow children c order f = semantic E c g := by
  sorry

theorem table_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    table children c order g = semantic E c g := by
  sorry

theorem value_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    value children c order g = optimum (Score E c g) := by
  sorry

theorem reachable_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (permit : V → V → Bool) (v : V) :
    reachable i permit v = true ↔ Walk (fun a b => N.arc a b ∧ permit a b = true) N.root v := by
  sorry

theorem single_child_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) :
    singleChild i u v = flag N L u v := by
  sorry

theorem charges_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) (h : N.arc u v) :
    charges i u v = flag N L u v := by
  sorry

theorem transit_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    transit c u xs = transit d u xs := by
  sorry

theorem fee_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    fee c xs = fee d xs := by
  sorry

theorem cost_agrees {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E)
    {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    t.cost c = t.cost d := by
  sorry

theorem run_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
      ∀ s : Trace V, s.gene = g → s.legal N.arc → t.budget N L ≤ s.budget N L := by
  sorry

theorem lower_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    ∃ z : ℤ, run i g = some z ∧ ∀ p : Switching N,
      ∃! t : Trace V, t.gene = g ∧ t.legal p.arc ∧ z ≤ t.budget N L ∧ t.budget N L ≤ t.dc p L := by
  sorry

theorem tight_iff {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    (∃ p : Switching N, ∃ t : Trace V, t.gene = g ∧ t.legal p.arc ∧ run i g = some (t.dc p L)) ↔
      ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
        Reaches N L (t.tightArc N L) := by
  sorry

theorem inside_used {V : Type*} (t : Trace V) : t.inside ⊆ t.used := by
  sorry

theorem accept_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) {t : Trace V} (ht : t.legal N.arc) :
    (fun a b => N.arc a b ∧ accept (charges i) t a b = true) = t.tightArc N L := by
  sorry

theorem certify_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) {t : Trace V} (ht : t.legal N.arc)
    (hl : t.gene.labels L) : certify i t = true ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  sorry

theorem supported_walk {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {a b : V} (h : Walk p.arc a b) (hl : Live p.arc L b) : Walk (Active p L) a b := by
  sorry

theorem active_span {V : Type*} {N : RankedNetwork V} (p : Switching N) (L : Set V) :
    Span N L N.root (Active p L) := by
  sorry

theorem select_span {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ p : Switching N, ∀ u v, D u v → p.arc u v := by
  sorry

theorem extra_above {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hs : ∀ u v, D u v → p.arc u v)
    {u v : V} (ha : Active p L u v) (he : ¬D u v) : Walk p.arc v r := by
  sorry

theorem span_switching {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hL : Sinks N L) :
    ∃ p : Switching N, (∀ u v, D u v → Active p L u v) ∧
      ∀ u v, Active p L u v → ¬D u v → Walk p.arc v r ∧ ¬Retained p L u := by
  sorry

theorem span_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {r : V}
    {D : V → V → Prop} (h : Span N L r D) (g : Gene V) (hl : g.labels L) :
    ∃ t : Trace V, t.gene = g ∧ t.legal D ∧ Walk D r t.top := by
  sorry

theorem span_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L)
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ z : ℤ, run i g = some z ∧ ∃! t : Trace V, t.gene = g ∧ t.legal D ∧
      z ≤ (t.cost (fun u v => bit (∃ w, w ≠ v ∧ D u w)) : ℤ) - g.edges := by
  sorry

theorem endpointSlot_spec (e : Fin m) (b : Bool) :
    G.port (endpoint G e b) (endpointSlot G e b) = e := by
  sorry

theorem port_arc (v : Fin n) (j : Fin 3) :
    Arc G (portParent v j) (.retic (G.port v j)) := by
  sorry

theorem incidenceParent_arc (e : Fin m) (b : Bool) :
    Arc G (incidenceParent G e b) (.retic e) := by
  sorry

theorem vertexTag_portParent (v : Fin n) (j : Fin 3) :
    vertexTag (portParent (m := m) v j) = some v := by
  sorry

theorem vertexTag_incidenceParent (e : Fin m) (b : Bool) :
    vertexTag (incidenceParent G e b) = some (endpoint G e b) := by
  sorry

theorem incidenceParents_ne (e : Fin m) :
    incidenceParent G e false ≠ incidenceParent G e true := by
  sorry

theorem portParent_eq_incidenceParent (v : Fin n) (j : Fin 3) (e : Fin m) (b : Bool)
    (hj : G.port v j = e) (hv : endpoint G e b = v) :
    portParent v j = incidenceParent G e b := by
  sorry

theorem arc_retic_ports (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔ ∃ v j, u = portParent v j ∧ G.port v j = e := by
  sorry

theorem arc_retic_iff (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔
      u = incidenceParent G e false ∨ u = incidenceParent G e true := by
  sorry

theorem no_arc_to_root (hn : 2 ≤ n) (u : Node n m) : ¬Arc G u (rootNode hn) := by
  sorry

theorem arc_mark_parent (hn : 2 ≤ n) (u : Node n m) (v : Fin n) :
    Arc G u (.mark v) ↔ u = .spine (spineParent hn v) := by
  sorry

theorem arc_branch_parent (u : Node n m) (v : Fin n) :
    Arc G u (.branch v) ↔ u = .mark v := by
  sorry

theorem arc_leaf_parent (u : Node n m) (e : Fin m) :
    Arc G u (.leaf e) ↔ u = .retic e := by
  sorry

theorem arc_spine_parent (u : Node n m) (i : Fin (n - 1)) (hi : 0 < i.val) :
    Arc G u (.spine i) ↔ u = .spine ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  sorry

theorem spine_outdegree (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (outNeighbors G (.spine i)).card = 2 := by
  sorry

theorem constructed_binary (hn : 2 ≤ n) : BinaryShape G hn := by
  sorry

theorem arc_increases (u v : Node n m) (h : Arc G u v) : nodeRank u < nodeRank v := by
  sorry

theorem incoming_unique_nonretic (hn : 2 ≤ n) (v : Node n m)
    (hv : v ≠ rootNode hn) (hr : ∀ e, v ≠ .retic e) : ∃! u, Arc G u v := by
  sorry

theorem reticulation_leaf_child (e : Fin m) (u : Node n m) :
    Arc G (.retic e) u ↔ u = .leaf e := by
  sorry

theorem reticulation_visible (hn : 2 ≤ n) (e : Fin m) :
    ¬Walk (AvoidArc (Arc G) {Node.retic e}) (rootNode hn) (.leaf e) := by
  sorry

theorem tag_portParent (f : Fin m → Bool) (v : Fin n) (j : Fin 3) :
    tag G f (portParent v j) = some v := by
  sorry

theorem tag_incidenceParent (f : Fin m → Bool) (e : Fin m) (b : Bool) :
    tag G f (incidenceParent G e b) = some (endpoint G e b) := by
  sorry

theorem selected_retic_iff (f : Fin m → Bool) (u : Node n m) (e : Fin m) :
    SelectedArc G f u (.retic e) ↔ u = incidenceParent G e (f e) := by
  sorry

theorem selected_nonretic_iff (f : Fin m → Bool) (u v : Node n m)
    (hr : ∀ e, v ≠ .retic e) : SelectedArc G f u v ↔ Arc G u v := by
  sorry

theorem selected_is_switching (hn : 2 ≤ n) (f : Fin m → Bool) :
    IsSwitching G hn (SelectedArc G f) := by
  sorry

theorem all_switchings (hn : 2 ≤ n) (E : Node n m → Node n m → Prop) :
    IsSwitching G hn E ↔ ∃ f : Fin m → Bool, E = SelectedArc G f := by
  sorry

theorem switching_root_connected (hn : 2 ≤ n) (E : Node n m → Node n m → Prop)
    (hE : IsSwitching G hn E) (v : Node n m) : Walk E (rootNode hn) v := by
  sorry

theorem constructed_root_connected (hn : 2 ≤ n) (v : Node n m) :
    Walk (Arc G) (rootNode hn) v := by
  sorry

theorem selected_preserves_tag (f : Fin m → Bool) (a : Fin n) (u v : Node n m)
    (h : SelectedArc G f u v) (hu : tag G f u = some a) : tag G f v = some a := by
  sorry

theorem walk_preserves_tag (f : Fin m → Bool) (a : Fin n) {u v : Node n m}
    (h : Walk (SelectedArc G f) u v) : tag G f u = some a → tag G f v = some a := by
  sorry

theorem owner_incident (f : Fin m → Bool) (e : Fin m) :
    G.tail e = owner G f e ∨ G.head e = owner G f e := by
  sorry

theorem mark_reaches_leaf (f : Fin m → Bool) (v : Fin n) (e : Fin m) :
    Walk (SelectedArc G f) (.mark v) (.leaf e) ↔ owner G f e = v := by
  sorry

theorem mark_live_iff (f : Fin m → Bool) (v : Fin n) :
    Live (SelectedArc G f) (taxonLeaves n m) (.mark v) ↔ ∃ e, owner G f e = v := by
  sorry

theorem survivors_eq_used (f : Fin m → Bool) : survivors G f = used G f := by
  sorry

theorem survivors_cover (f : Fin m → Bool) : Cover G (survivors G f) := by
  sorry

theorem cover_lifts (C : Finset (Fin n)) (hC : Cover G C) :
    ∃ f : Fin m → Bool, survivors G f ⊆ C := by
  sorry

theorem pruned_independent (f : Fin m → Bool) : Independent G (prunedMarks G f) := by
  sorry

theorem complement_cover (I : Finset (Fin n)) (hI : Independent G I) :
    Cover G (Finset.univ \ I) := by
  sorry

theorem independent_lifts (I : Finset (Fin n)) (hI : Independent G I) :
    ∃ f : Fin m → Bool, I ⊆ prunedMarks G f := by
  sorry

theorem prunes_marked_iff (f : Fin m → Bool) (I : Finset (Fin n)) :
    Prunes (SelectedArc G f) (taxonLeaves n m) (markedSet I) ↔ I ⊆ prunedMarks G f := by
  sorry

theorem marked_joint_pruning_iff (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet I)) ↔ Independent G I := by
  sorry

theorem each_mark_prunable (hn : 2 ≤ n) (v : Fin n) :
    ∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet {v}) := by
  sorry

theorem adjacent_marks_not_jointly_prunable (hn : 2 ≤ n) (e : Fin m) :
    ¬∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m)
        (markedSet {G.tail e, G.head e}) := by
  sorry

theorem weight_mono {n : ℕ} (w : Fin n → ℕ) {A B : Finset (Fin n)} (h : A ⊆ B) :
    weight w A ≤ weight w B := by
  sorry

theorem weight_unit {n : ℕ} (C : Finset (Fin n)) : weight (fun _ => 1) C = C.card := by
  sorry

theorem survival_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    SurvivalFeasible G w k ↔ CoverFeasible G w k := by
  sorry

theorem pruning_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    PruningFeasible G w k ↔ IndependentFeasible G w k := by
  sorry

theorem minimum_survival_eq_cover (w : Fin n → ℕ) (k : ℕ) :
    IsLeast {q | ∃ f : Fin m → Bool, weight w (survivors G f) = q} k ↔
      IsLeast {q | ∃ C : Finset (Fin n), Cover G C ∧ weight w C = q} k := by
  sorry

theorem maximum_pruning_eq_independent (w : Fin n → ℕ) (k : ℕ) :
    IsGreatest {q | ∃ f : Fin m → Bool, weight w (prunedMarks G f) = q} k ↔
      IsGreatest {q | ∃ I : Finset (Fin n), Independent G I ∧ weight w I = q} k := by
  sorry

theorem survival_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * weight w (survivors G f) ≤ p * z) ↔
      ∃ C : Finset (Fin n), Cover G C ∧ q * weight w C ≤ p * z := by
  sorry

theorem pruning_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * z ≤ p * weight w (prunedMarks G f)) ↔
      ∃ I : Finset (Fin n), Independent G I ∧ q * z ≤ p * weight w I := by
  sorry

end SwitchingPruningChallenge
