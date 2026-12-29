module

public import RFOrder.Defs
public import RFOrder.ReconDefs
public import RFOrder.MarkDefs
public import RFOrder.CountDefs

@[expose] public section
namespace RFOrderChallenge
open RFOrder
open Finset Relation
open scoped Classical

theorem symmetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) : twice G H = twice H G := by
  sorry

theorem triangle {V W U L : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype L]
    (G : Net V L) (H : Net W L) (K : Net U L) :
    twice G K ≤ twice G H + twice H K := by
  sorry

theorem zeroCounts {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) :
    twice G H = 0 ↔ ∀ c, (fiber G c).card = (fiber H c).card := by
  sorry

theorem mapPath {V W L : Type} (G : Net V L) (H : Net W L) (f : V → W)
    (edges : ∀ x y, G.arc x y → H.arc (f x) (f y)) (x y : V) (p : reach G x y) :
    reach H (f x) (f y) := by
  sorry

theorem isometric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (iso : Iso G H) : twice G H = 0 := by
  sorry

theorem smaller {V L : Type} [Fintype V] (G : Net V L) (x y : V)
    (xy : reach G x y) (ne : x ≠ y) : size G y < size G x := by
  sorry

theorem local_sets {V L : Type} [Fintype V] [Fintype L]
    (G : Net V L) (c : V → Finset L) : Realizes G c ↔ c = cl G := by
  sorry

theorem local_criterion {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) :
    twice G H = 0 ↔ ∃ e : V ≃ W, Realizes H (cl G ∘ e.symm) := by
  sorry

theorem lastStep {V L : Type} (G : Net V L) (x y : V) (p : reach G x y) (ne : x ≠ y) :
    ∃ u, reach G x u ∧ G.arc u y := by
  sorry

theorem witness {V L : Type} [Fintype V] (G : Net V L) (tc : treeChild G) (x : V) :
    ∃ i, reach G x (G.tip i) ∧ ∀ y, reach G y (G.tip i) → reach G x y ∨ reach G y x := by
  sorry

theorem comparable {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (tc : treeChild G) :
    PCC G := by
  sorry

theorem clockPath {V L : Type} (G : Net V L) (t : V → ℕ) (law : timeLaw G t)
    (x y : V) (h : reach G x y) : t x ≤ t y := by
  sorry

theorem temporalCover {V L : Type} (G : Net V L) (t : V → ℕ)
    (law : timeLaw G t) (ns : noStack G) (x y : V) : ¬ extra G x y := by
  sorry

theorem nested {V L : Type} [Fintype L] (G : Net V L) (x y : V) (p : reach G x y) :
    cl G y ⊆ cl G x := by
  sorry

theorem strictRank {V L : Type} [Fintype V] [Fintype L] (G : Net V L)
    (x y : V) (p : reach G x y) (ne : x ≠ y) (eq : cl G x = cl G y) :
    rank G y < rank G x := by
  sorry

theorem inject {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G) :
    Function.Injective (code G) := by
  sorry

theorem ranks {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G)
    (c : Finset L) : (fiber G c).image (rank G) = range (fiber G c).card := by
  sorry

theorem matchCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) (x : V) :
    ∃ y, code H y = code G x := by
  sorry

theorem alignment {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) :
    ∃ e : V ≃ W, ∀ x, code H (e x) = code G x := by
  sorry

theorem readOrder {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (p : PCC G)
    (x y : V) : reach G x y ↔
    cl G y ⊆ cl G x ∧ (cl G x = cl G y → rank G y ≤ rank G x) := by
  sorry

theorem transport {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (e : V ≃ W) (same : ∀ x, code H (e x) = code G x) :
    sameOrder G H e ∧ ∀ i, e (G.tip i) = H.tip i := by
  sorry

theorem orderCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) (x : V) :
    code H (e x) = code G x := by
  sorry

theorem orderZero {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) : twice G H = 0 := by
  sorry

theorem coverArc {V L : Type} (G : Net V L) (x y : V) (h : cover G x y) :
    G.arc x y := by
  sorry

theorem transferCover {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x y : V) : cover G x y ↔ cover H (e x) (e y) := by
  sorry

theorem exactTest {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H) :
    (twice G H = 0 → Iso G H) ↔
    ∀ e : V ≃ W, sameOrder G H e → (∀ i, e (G.tip i) = H.tip i) →
      ∀ x y, extra G x y ↔ extra H (e x) (e y) := by
  sorry

theorem semiRegular {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (freeG : ∀ x y, ¬ extra G x y) (freeH : ∀ x y, ¬ extra H x y) :
    twice G H = 0 ↔ Iso G H := by
  sorry

theorem unary {V L : Type} (G : Net V L) (tc : treeChild G) (bound : cap G 1) :
    noStack G := by
  sorry

theorem timedMetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (tg : treeChild G) (th : treeChild H)
    (u : V → ℕ) (v : W → ℕ) (gu : timeLaw G u) (hv : timeLaw H v)
    (sg : noStack G) (sh : noStack H) : twice G H = 0 ↔ Iso G H := by
  sorry

theorem collision :
    ∃ G H : Net (Fin 9) (Fin 4), family G 2 ∧ family H 2 ∧ twoParents G ∧
      twoParents H ∧ twice G H = 0 ∧ ¬ Iso G H := by
  sorry

theorem threshold (d : ℕ) :
    (∀ {V W L : Type} [Fintype V] [Fintype W] [Fintype L] (G : Net V L) (H : Net W L),
      family G d → family H d → (twice G H = 0 ↔ Iso G H)) ↔ d ≤ 1 := by
  sorry

theorem criterion {V L : Type} (G : Net V L) (m : V → Prop) (r : Rule G m)
    (allm : completeMarks G m) (x y : V) :
    extra G x y ↔ m y ∧ (¬ ∃ z, extra G y z) ∧ m x ∧ reach G x y ∧ x ≠ y ∧
      ∀ z, m z → reach G z y → z ≠ y → reach G z x := by
  sorry

theorem shortcuts {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : extra G x y ↔ extra H (e x) (e y) := by
  sorry

theorem recover {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : G.arc x y ↔ H.arc (e x) (e y) := by
  sorry

theorem separate {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (m : V → Prop) (t : W → Prop)
    (agree : ∀ e : V ≃ W, sameOrder G H e → ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t) :
    twice G H = 0 ↔ Iso G H := by
  sorry

theorem transferToken {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x : V) : token G x ↔ token H (e x) := by
  sorry

theorem forced {V L : Type} (G : Net V L) (r : reduced G) :
    completeMarks G (token G) := by
  sorry

theorem mainResult {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (redG : reduced G) (redH : reduced H)
    (rg : Rule G (token G)) (rh : Rule H (token H)) :
    twice G H = 0 ↔ Iso G H := by
  sorry

theorem cover_paths {V L : Type} [Fintype V] (G : Net V L) (x y : V) :
    ReflTransGen (cover G) x y ↔ reach G x y := by
  sorry

theorem equal_times {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (law : ClockCover G h t) (x y : V) (p : reach G x y) :
    t x = t y ↔ ∀ z, Strict G x z → reach G z y → h z := by
  sorry

theorem shortcut_head {V L : Type} (G : Net V L) (x y : V) (e : extra G x y) :
    hybrid G y := by
  sorry

theorem cover_exits {V L : Type} [Fintype V] (G : Net V L) (tc : treeChild G)
    (r : reduced G) (t : V → ℕ) (law : timeLaw G t) : SplitEvents G (hybrid G) := by
  sorry

theorem make_choice {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) (ok : Choice G h t e) :
    ∃ H : Net V L, H.arc = e ∧ H.tip = G.tip ∧ (∀ x y, reach H x y ↔ reach G x y) ∧
    hybrid H = h ∧ treeChild H ∧ reduced H ∧ timeLaw H t := by
  sorry

theorem all_choices {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) :
    Choice G h t e ↔ ∃ H : Net V L, H.arc = e ∧ H.tip = G.tip ∧
      (∀ x y, reach H x y ↔ reach G x y) ∧ hybrid H = h ∧
      treeChild H ∧ reduced H ∧ timeLaw H t := by
  sorry

theorem independent_times {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t u : V → ℕ) (f : ClockCover G h t) (g : ClockCover G h u) (x y : V) :
    Free G h t x y ↔ Free G h u x y := by
  sorry

theorem least_closed {V L : Type} (G : Net V L) (s : V → Prop) :
    ClosedMarks G s (leastMarks G s) := by
  sorry

theorem stamp_clock {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (law : ClosedMarks G s h) : ClockCover G h (stampFor G h) := by
  sorry

theorem marks_necessary {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) (seed : ∀ v, s v → h v) (ok : Choice G h t e) :
    ClosedMarks G s h ∧ Admits G h := by
  sorry

theorem marks_sufficient {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (law : ClosedMarks G s h) (valid : Admits G h) :
    Choice G h (stampFor G h) (maximalArcs G h) := by
  sorry

theorem closure_test {V L : Type} [Fintype V] (G : Net V L) (s : V → Prop) :
    Admits G (leastMarks G s) ↔
      ∃ h t e, (∀ v, s v → h v) ∧ Choice G h t e := by
  sorry

theorem stack_alternative {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (ok : Choice G h (stampFor G h) (maximalArcs G h))
    (p y : V) (c : cover G p y) (hp : h p) (hy : h y) :
    ∃ e, Choice G h (stampFor G h) e ∧ e ≠ maximalArcs G h := by
  sorry

theorem unique_completion {V L : Type} [Fintype V] (G : Net V L)
    (valid : Admits G (leastMarks G (fun _ => False))) :
    (∃! e, ∃ h t, Choice G h t e) ↔
      (∀ p y, cover G p y → leastMarks G (fun _ => False) p →
        leastMarks G (fun _ => False) y → False) ∧
      (∀ z, ¬ leastMarks G (fun _ => False) z →
        ¬ Admits G (leastMarks G (fun v => v = z))) := by
  sorry

theorem incoming {V L : Type} (G : Net V L) (s h : V → Prop) (t : V → ℕ)
    (e : V → V → Prop) (law : ClosedMarks G s h) (ok : Admits G h)
    (between : ∀ a b, (cover G a b → e a b) ∧ (e a b → cover G a b ∨ Free G h t a b))
    (y : V) :
    (h y ↔ TwoIn e y) ↔
      (h y → ¬TwoIn (cover G) y → ∃ a, e a y ∧ ¬cover G a y) := by
  sorry

theorem choices_count {V : Type} [Fintype V] (options : V → Finset V)
    (need : V → Prop) :
    Fintype.card ((y : V) → ↥(selections options need y)) =
      ∏ y, (2 ^ (options y).card - if need y then 1 else 0) := by
  sorry

end RFOrderChallenge
