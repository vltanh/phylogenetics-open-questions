import Mathlib

/-!
Finite graph semantics for tournament-to-cotree editing.

Every leaf is a different vertex by construction. The shape is arbitrary and a
label equivalence transports its vertices to the input vertex set; in particular
no fixed topology or fixed taxon-count restriction is imposed.

The only external phylogenetic bridge is the published characterization of Fitch
graphs by Fitch cotrees. `Fitch` below is that structural cotree condition, not an
axiom asserting the editing theorem.
-/

namespace FitchEditing

open scoped BigOperators

inductive Shape where
  | tip
  | fork (left right : Shape)
  deriving DecidableEq

abbrev Shape.Leaf (s : Shape) : Type :=
  Shape.rec Unit (fun _ _ a b => Sum a b) s

def Shape.leafFintype : (s : Shape) → Fintype s.Leaf
  | .tip => inferInstanceAs (Fintype Unit)
  | .fork a b =>
    letI := a.leafFintype
    letI := b.leafFintype
    inferInstanceAs (Fintype (Sum a.Leaf b.Leaf))

instance (s : Shape) : Fintype s.Leaf := s.leafFintype

def Shape.leafDecidableEq : (s : Shape) → DecidableEq s.Leaf
  | .tip => inferInstanceAs (DecidableEq Unit)
  | .fork a b =>
    letI := a.leafDecidableEq
    letI := b.leafDecidableEq
    inferInstanceAs (DecidableEq (Sum a.Leaf b.Leaf))

instance (s : Shape) : DecidableEq s.Leaf := s.leafDecidableEq

inductive Mode where
  | parallel
  | series
  | forward
  | backward
  deriving DecidableEq

def Mode.lr : Mode → Bool
  | .parallel => false
  | .series => true
  | .forward => true
  | .backward => false

def Mode.rl : Mode → Bool
  | .parallel => false
  | .series => true
  | .forward => false
  | .backward => true

inductive Cotree : Shape → Type where
  | tip : Cotree .tip
  | fork {a b : Shape} (mode : Mode) (left : Cotree a) (right : Cotree b) :
      Cotree (.fork a b)

def Cotree.arc : {s : Shape} → Cotree s → s.Leaf → s.Leaf → Bool
  | .tip, .tip, _, _ => false
  | .fork _ _, .fork _ l _, .inl x, .inl y => l.arc x y
  | .fork _ _, .fork _ _ r, .inr x, .inr y => r.arc x y
  | .fork _ _, .fork m _ _, .inl _, .inr _ => m.lr
  | .fork _ _, .fork m _ _, .inr _, .inl _ => m.rl

def Cotree.Ordered : {s : Shape} → Cotree s → Prop
  | _, .tip => True
  | _, .fork .parallel _ _ => False
  | _, .fork .series _ _ => False
  | _, .fork .forward l r => l.Ordered ∧ r.Ordered
  | _, .fork .backward l r => l.Ordered ∧ r.Ordered

def Cotree.AllParallel : {s : Shape} → Cotree s → Prop
  | _, .tip => True
  | _, .fork .parallel l r => l.AllParallel ∧ r.AllParallel
  | _, .fork _ _ _ => False

def Cotree.NoSeries : {s : Shape} → Cotree s → Prop
  | _, .tip => True
  | _, .fork .series _ _ => False
  | _, .fork _ l r => l.NoSeries ∧ r.NoSeries

/-- Binary version of the published Fitch-cotree restrictions. -/
def Cotree.Fitch : {s : Shape} → Cotree s → Prop
  | _, .tip => True
  | _, .fork .parallel l r => l.AllParallel ∧ r.AllParallel
  | _, .fork .series l r => l.Fitch ∧ r.Fitch
  | _, .fork .forward l r => l.Fitch ∧ r.Fitch ∧ l.NoSeries
  | _, .fork .backward l r => l.Fitch ∧ r.Fitch ∧ r.NoSeries

abbrev Rel (V : Type*) := V → V → Bool
abbrev Weight (V : Type*) := V → V → ℕ

def pull {V W : Type*} {B : Type*} (f : V → W) (R : W → W → B) : V → V → B :=
  fun x y => R (f x) (f y)

structure Tournament {V : Type*} (T : Rel V) : Prop where
  diagonal : ∀ x, T x x = false
  reverse : ∀ x y, x ≠ y → T y x = !(T x y)

def SymmetricWeight {V : Type*} (w : Weight V) : Prop := ∀ x y, w x y = w y x

def mismatch (input output : Bool) (weight : ℕ) : ℕ :=
  if input = output then 0 else weight

/-- Literal sum of costs of changed directed arcs, with no recursive shortcut. -/
def literalCost {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf) (c : Cotree s) : ℕ :=
  ∑ x, ∑ y, mismatch (T x y) (c.arc x y) (w x y)

def backwardTerm {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (x y : s.Leaf) : ℕ :=
  if c.arc x y && T y x then w x y else 0

/-- The weight of input arcs going backwards in the output ordering. -/
def backwardCost {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf) (c : Cotree s) : ℕ :=
  ∑ x, ∑ y, backwardTerm T w c x y

def crossWeight {a b : Shape} (w : Weight (Shape.fork a b).Leaf) : ℕ :=
  ∑ x : a.Leaf, ∑ y : b.Leaf, w (.inl x) (.inr y)

/-- Backward weight when the left block is placed first. -/
def backLR {a b : Shape} (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) : ℕ :=
  ∑ x : a.Leaf, ∑ y : b.Leaf,
    if T (.inr y) (.inl x) then w (.inl x) (.inr y) else 0

/-- Backward weight when the right block is placed first. -/
def backRL {a b : Shape} (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) : ℕ :=
  ∑ x : a.Leaf, ∑ y : b.Leaf,
    if T (.inl x) (.inr y) then w (.inl x) (.inr y) else 0

def crossCost {a b : Shape} (m : Mode) (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) : ℕ :=
  match m with
  | .parallel | .series => crossWeight w
  | .forward => 2 * backLR T w
  | .backward => 2 * backRL T w

/-- A useful recursive evaluation, proved equal to `literalCost` in Main. -/
def editCost : {s : Shape} → Rel s.Leaf → Weight s.Leaf → Cotree s → ℕ
  | _, _, _, .tip => 0
  | _, T, w, .fork m l r =>
    editCost (pull Sum.inl T) (pull Sum.inl w) l +
    editCost (pull Sum.inr T) (pull Sum.inr w) r + crossCost m T w

/-- At a symmetric node choose the better of its two block orders. -/
def round : {s : Shape} → Rel s.Leaf → Weight s.Leaf → Cotree s → Cotree s
  | _, _, _, .tip => .tip
  | _, T, w, .fork m l r =>
    let l' := round (pull Sum.inl T) (pull Sum.inl w) l
    let r' := round (pull Sum.inr T) (pull Sum.inr w) r
    match m with
    | .forward => .fork .forward l' r'
    | .backward => .fork .backward l' r'
    | .parallel | .series =>
      if backLR T w ≤ backRL T w then .fork .forward l' r'
      else .fork .backward l' r'

abbrev CotreeClass := (s : Shape) → Cotree s → Prop

def ContainsOrders (C : CotreeClass) : Prop :=
  ∀ (s : Shape) (c : Cotree s), c.Ordered → C s c

def fitchClass : CotreeClass := fun _ c => c.Fitch
def cographClass : CotreeClass := fun _ _ => True

/-- Arbitrary cotree shapes and arbitrary bijective vertex labels are quantified. -/
def EditFeasible {V : Type*} (C : CotreeClass) (T : Rel V) (w : Weight V) (budget : ℕ) : Prop :=
  ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
    C s c ∧ literalCost (pull lab T) (pull lab w) c ≤ budget

def RankingFeasible {V : Type*} (T : Rel V) (w : Weight V) (budget : ℕ) : Prop :=
  ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
    c.Ordered ∧ backwardCost (pull lab T) (pull lab w) c ≤ budget

def RankingValues {V : Type*} (T : Rel V) (w : Weight V) : Set ℕ :=
  {k | ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
    c.Ordered ∧ backwardCost (pull lab T) (pull lab w) c = k}

def EditValues {V : Type*} (C : CotreeClass) (T : Rel V) (w : Weight V) : Set ℕ :=
  {k | ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
    C s c ∧ literalCost (pull lab T) (pull lab w) c = k}

/-- An actual binary edge-marked tree, with the same typed leaf convention. -/
inductive MarkedTree : Shape → Type where
  | tip : MarkedTree .tip
  | fork {a b : Shape} (markLeft markRight : Bool)
      (left : MarkedTree a) (right : MarkedTree b) : MarkedTree (.fork a b)

def MarkedTree.active : {s : Shape} → MarkedTree s → s.Leaf → Bool
  | _, .tip, _ => false
  | _, .fork ml _ l _, .inl x => ml || l.active x
  | _, .fork _ mr _ r, .inr x => mr || r.active x

/-- A mark on the path from the pair's LCA to its second leaf. -/
def MarkedTree.xenology : {s : Shape} → MarkedTree s → s.Leaf → s.Leaf → Bool
  | _, .tip, _, _ => false
  | _, .fork _ _ l _, .inl x, .inl y => l.xenology x y
  | _, .fork _ _ _ r, .inr x, .inr y => r.xenology x y
  | _, .fork _ mr _ r, .inl _, .inr y => mr || r.active y
  | _, .fork ml _ l _, .inr _, .inl y => ml || l.active y

def combShape : ℕ → Shape
  | 0 => .tip
  | n + 1 => .fork .tip (combShape n)

def combOrder : (n : ℕ) → Cotree (combShape n)
  | 0 => .tip
  | n + 1 => .fork .forward .tip (combOrder n)

def markedComb : (n : ℕ) → MarkedTree (combShape n)
  | 0 => .tip
  | n + 1 => .fork false true .tip (markedComb n)

end FitchEditing
