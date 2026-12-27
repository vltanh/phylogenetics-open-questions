module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Image
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

structure Net (V L : Type) where
  arc : V → V → Prop
  tip : L → V
  proper : ∀ a b, arc a b → a ≠ b
  anti : ∀ a b, ReflTransGen arc a b → ReflTransGen arc b a → a = b
  terminal : ∀ i b, ReflTransGen arc (tip i) b → tip i = b

variable {V W L : Type}

def reach (G : Net V L) := ReflTransGen G.arc

def cover (G : Net V L) (x y : V) : Prop :=
  reach G x y ∧ x ≠ y ∧ ∀ z, reach G x z → reach G z y → x = z ∨ z = y

def extra (G : Net V L) (x y : V) := G.arc x y ∧ ¬cover G x y

def token (G : Net V L) (x : V) : Prop :=
  (∃! y, cover G x y) ∧ ∀ u v, cover G u x → cover G v x → u = v

def reduced (G : Net V L) : Prop :=
  ∀ x, (∃! y, G.arc x y) → (∀ u v, G.arc u x → G.arc v x → u = v) → False

structure Rule (G : Net V L) (m : V → Prop) : Prop where
  ends : ∀ x y, extra G x y → m x ∧ m y
  nearest : ∀ x y, extra G x y → ∀ z, m z → reach G z y → z ≠ y → reach G z x
  stop : ∀ x y z, extra G x y → extra G y z → False

def completeMarks (G : Net V L) (m : V → Prop) : Prop :=
  ∀ x, m x → (∃ y, extra G x y) ∨ (∃ y, extra G y x)

def sameOrder (G : Net V L) (H : Net W L) (e : V ≃ W) :=
  ∀ x y, reach G x y ↔ reach H (e x) (e y)

def Iso (G : Net V L) (H : Net W L) :=
  ∃ e : V ≃ W, (∀ i, e (G.tip i) = H.tip i) ∧ ∀ x y, G.arc x y ↔ H.arc (e x) (e y)

def size [Fintype V] (G : Net V L) (x : V) :=
  (univ.filter fun z => reach G x z).card

def hybrid (G : Net V L) (x : V) : Prop :=
  ∃ a b, G.arc a x ∧ G.arc b x ∧ a ≠ b

def treeChild (G : Net V L) : Prop :=
  ∀ x, (∃ i, G.tip i = x) ∨ ∃ y, G.arc x y ∧ ¬ hybrid G y

def timeLaw (G : Net V L) (time : V → ℕ) : Prop :=
  ∀ x y, G.arc x y → (hybrid G y → time x = time y) ∧ (¬hybrid G y → time x < time y)

def noStack (G : Net V L) : Prop :=
  ∀ x y, G.arc x y → hybrid G x → hybrid G y → False

def cap (G : Net V L) (d : ℕ) : Prop :=
  ∀ x, hybrid G x → ∀ s : Finset V, (∀ y ∈ s, G.arc x y) → s.card ≤ d

def twoParents (G : Net V L) : Prop :=
  ∀ x, hybrid G x → ∃ a b, a ≠ b ∧ ∀ z, G.arc z x ↔ z = a ∨ z = b

def rooted (G : Net V L) : Prop :=
  ∃ r, ∀ v, reach G r v

def family (G : Net V L) (d : ℕ) : Prop :=
  rooted G ∧ Function.Injective G.tip ∧ reduced G ∧ treeChild G ∧
  (∃ t, timeLaw G t) ∧ cap G d

variable [Fintype L]

def cl (G : Net V L) (x : V) : Finset L :=
  univ.filter fun i => reach G x (G.tip i)

def PCC (G : Net V L) : Prop :=
  ∀ x y, cl G y ⊆ cl G x → reach G x y ∨ reach G y x

def fiber [Fintype V] (G : Net V L) (c : Finset L) :=
  univ.filter fun x => cl G x = c

def below [Fintype V] (G : Net V L) (x : V) :=
  (fiber G (cl G x)).filter fun z => reach G x z ∧ x ≠ z

def rank [Fintype V] (G : Net V L) (x : V) := (below G x).card

def code [Fintype V] (G : Net V L) (x : V) := (cl G x, rank G x)

def gap (x y : ℕ) := x - y + (y - x)

def twice [Fintype V] [Fintype W] (G : Net V L) (H : Net W L) :=
  ∑ c : Finset L, gap (fiber G c).card (fiber H c).card

end RFOrder

namespace RFOrderChallenge
open RFOrder Finset Relation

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

theorem coverArc {V L : Type} (G : Net V L) (x y : V) (h : cover G x y) :
    G.arc x y := by
  sorry

theorem transferCover {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x y : V) : cover G x y ↔ cover H (e x) (e y) := by
  sorry

theorem transferToken {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x : V) : token G x ↔ token H (e x) := by
  sorry

theorem forced {V L : Type} (G : Net V L) (r : reduced G) :
    completeMarks G (token G) := by
  sorry

theorem smaller {V L : Type} [Fintype V] (G : Net V L) (x y : V)
    (xy : reach G x y) (ne : x ≠ y) : size G y < size G x := by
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

theorem separate {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (m : V → Prop) (t : W → Prop)
    (agree : ∀ e : V ≃ W, sameOrder G H e → ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t) :
    twice G H = 0 ↔ Iso G H := by
  sorry

theorem mainResult {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (redG : reduced G) (redH : reduced H)
    (rg : Rule G (token G)) (rh : Rule H (token H)) :
    twice G H = 0 ↔ Iso G H := by
  sorry

theorem semiRegular {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (freeG : ∀ x y, ¬ extra G x y) (freeH : ∀ x y, ¬ extra H x y) :
    twice G H = 0 ↔ Iso G H := by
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

theorem exactTest {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H) :
    (twice G H = 0 → Iso G H) ↔
    ∀ e : V ≃ W, sameOrder G H e → (∀ i, e (G.tip i) = H.tip i) →
      ∀ x y, extra G x y ↔ extra H (e x) (e y) := by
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

end RFOrderChallenge
