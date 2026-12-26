module
public import RFOrder.Threshold
public section

namespace RFOrderChallenge
open RFOrder Finset Relation

theorem nested {V L : Type} [Fintype L] (G : Net V L) (x y : V) (p : reach G x y) :
    cl G y ⊆ cl G x :=
  RFOrder.nested G x y p

theorem strictRank {V L : Type} [Fintype V] [Fintype L] (G : Net V L)
    (x y : V) (p : reach G x y) (ne : x ≠ y) (eq : cl G x = cl G y) :
    rank G y < rank G x :=
  RFOrder.strictRank G x y p ne eq

theorem inject {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G) :
    Function.Injective (code G) :=
  RFOrder.inject G h

theorem ranks {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G)
    (c : Finset L) : (fiber G c).image (rank G) = range (fiber G c).card :=
  RFOrder.ranks G h c

theorem matchCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) (x : V) :
    ∃ y, code H y = code G x :=
  RFOrder.matchCode G H p q counts x

theorem alignment {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) :
    ∃ e : V ≃ W, ∀ x, code H (e x) = code G x :=
  RFOrder.alignment G H p q counts

theorem readOrder {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (p : PCC G)
    (x y : V) : reach G x y ↔
    cl G y ⊆ cl G x ∧ (cl G x = cl G y → rank G y ≤ rank G x) :=
  RFOrder.readOrder G p x y

theorem transport {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (e : V ≃ W) (same : ∀ x, code H (e x) = code G x) :
    sameOrder G H e ∧ ∀ i, e (G.tip i) = H.tip i :=
  RFOrder.transport G H p q e same

theorem coverArc {V L : Type} (G : Net V L) (x y : V) (h : cover G x y) :
    G.arc x y :=
  RFOrder.coverArc G x y h

theorem transferCover {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x y : V) : cover G x y ↔ cover H (e x) (e y) :=
  RFOrder.transferCover G H e ord x y

theorem transferToken {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x : V) : token G x ↔ token H (e x) :=
  RFOrder.transferToken G H e ord x

theorem forced {V L : Type} (G : Net V L) (r : reduced G) :
    completeMarks G (token G) :=
  RFOrder.forced G r

theorem smaller {V L : Type} [Fintype V] (G : Net V L) (x y : V)
    (xy : reach G x y) (ne : x ≠ y) : size G y < size G x :=
  RFOrder.smaller G x y xy ne

theorem criterion {V L : Type} (G : Net V L) (m : V → Prop) (r : Rule G m)
    (allm : completeMarks G m) (x y : V) :
    extra G x y ↔ m y ∧ (¬ ∃ z, extra G y z) ∧ m x ∧ reach G x y ∧ x ≠ y ∧
      ∀ z, m z → reach G z y → z ≠ y → reach G z x :=
  RFOrder.criterion G m r allm x y

theorem shortcuts {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : extra G x y ↔ extra H (e x) (e y) :=
  RFOrder.shortcuts G H e ord m t agree rg rh mg mh x y

theorem recover {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : G.arc x y ↔ H.arc (e x) (e y) :=
  RFOrder.recover G H e ord m t agree rg rh mg mh x y

theorem symmetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) : twice G H = twice H G :=
  RFOrder.symmetric G H

theorem triangle {V W U L : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype L]
    (G : Net V L) (H : Net W L) (K : Net U L) :
    twice G K ≤ twice G H + twice H K :=
  RFOrder.triangle G H K

theorem zeroCounts {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) :
    twice G H = 0 ↔ ∀ c, (fiber G c).card = (fiber H c).card :=
  RFOrder.zeroCounts G H

theorem mapPath {V W L : Type} (G : Net V L) (H : Net W L) (f : V → W)
    (edges : ∀ x y, G.arc x y → H.arc (f x) (f y)) (x y : V) (p : reach G x y) :
    reach H (f x) (f y) :=
  RFOrder.mapPath G H f edges x y p

theorem isometric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (iso : Iso G H) : twice G H = 0 :=
  RFOrder.isometric G H iso

theorem separate {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (m : V → Prop) (t : W → Prop)
    (agree : ∀ e : V ≃ W, sameOrder G H e → ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t) :
    twice G H = 0 ↔ Iso G H :=
  RFOrder.separate G H p q m t agree rg rh mg mh

theorem mainResult {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (redG : reduced G) (redH : reduced H)
    (rg : Rule G (token G)) (rh : Rule H (token H)) :
    twice G H = 0 ↔ Iso G H :=
  RFOrder.mainResult G H p q redG redH rg rh

theorem semiRegular {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (freeG : ∀ x y, ¬ extra G x y) (freeH : ∀ x y, ¬ extra H x y) :
    twice G H = 0 ↔ Iso G H :=
  RFOrder.semiRegular G H p q freeG freeH

theorem orderCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) (x : V) :
    code H (e x) = code G x :=
  RFOrder.orderCode G H e ord lab x

theorem orderZero {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) : twice G H = 0 :=
  RFOrder.orderZero G H e ord lab

theorem exactTest {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H) :
    (twice G H = 0 → Iso G H) ↔
    ∀ e : V ≃ W, sameOrder G H e → (∀ i, e (G.tip i) = H.tip i) →
      ∀ x y, extra G x y ↔ extra H (e x) (e y) :=
  RFOrder.exactTest G H p q

theorem lastStep {V L : Type} (G : Net V L) (x y : V) (p : reach G x y) (ne : x ≠ y) :
    ∃ u, reach G x u ∧ G.arc u y :=
  RFOrder.lastStep G x y p ne

theorem witness {V L : Type} [Fintype V] (G : Net V L) (tc : treeChild G) (x : V) :
    ∃ i, reach G x (G.tip i) ∧ ∀ y, reach G y (G.tip i) → reach G x y ∨ reach G y x :=
  RFOrder.witness G tc x

theorem comparable {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (tc : treeChild G) :
    PCC G :=
  RFOrder.comparable G tc

theorem clockPath {V L : Type} (G : Net V L) (t : V → ℕ) (law : timeLaw G t)
    (x y : V) (h : reach G x y) : t x ≤ t y :=
  RFOrder.clockPath G t law x y h

theorem temporalCover {V L : Type} (G : Net V L) (t : V → ℕ)
    (law : timeLaw G t) (ns : noStack G) (x y : V) : ¬ extra G x y :=
  RFOrder.temporalCover G t law ns x y

theorem unary {V L : Type} (G : Net V L) (tc : treeChild G) (bound : cap G 1) :
    noStack G :=
  RFOrder.unary G tc bound

theorem timedMetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (tg : treeChild G) (th : treeChild H)
    (u : V → ℕ) (v : W → ℕ) (gu : timeLaw G u) (hv : timeLaw H v)
    (sg : noStack G) (sh : noStack H) : twice G H = 0 ↔ Iso G H :=
  RFOrder.timedMetric G H tg th u v gu hv sg sh

theorem collision :
    ∃ G H : Net (Fin 9) (Fin 4), family G 2 ∧ family H 2 ∧ twoParents G ∧
      twoParents H ∧ twice G H = 0 ∧ ¬ Iso G H :=
  RFOrder.collision

theorem threshold (d : ℕ) :
    (∀ {V W L : Type} [Fintype V] [Fintype W] [Fintype L] (G : Net V L) (H : Net W L),
      family G d → family H d → (twice G H = 0 ↔ Iso G H)) ↔ d ≤ 1 :=
  RFOrder.threshold d

end RFOrderChallenge
