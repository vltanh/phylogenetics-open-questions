module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace ConstrainedSearch

open Relation

variable {V H : Type}

abbrev Choice (H : Type) := H → Bool

structure Network (V H : Type) where
  tree : V → V → Prop
  ret : H → V
  parent : H → Bool → V
  rank : V → ℕ
  down : ∀ v w, tree v w → rank w < rank v
  entry : ∀ h b, rank (ret h) < rank (parent h b)

def Network.arc (N : Network V H) (x : Choice H) (v w : V) :=
  N.tree v w ∨ ∃ h, v = N.parent h (x h) ∧ w = N.ret h

def Network.below (N : Network V H) (x : Choice H) :=
  ReflTransGen (N.arc x)

def Network.unique (N : Network V H) :=
  ∀ x v w z, N.arc x v z → N.arc x w z → v = w

def apart (x y : Choice H) (h : H) := ∀ i, i ≠ h → x i = y i

/-- A vertex can reach the selected parent but misses the alternative. -/
def Network.side (N : Network V H) (v : V) (h : H) :=
  ∃ x : Choice H, N.below x v (N.parent h (x h)) ∧
    ¬N.below x v (N.parent h (!(x h)))

def Network.locality (N : Network V H) :=
  ∀ v i j, N.side v i → N.side v j → i = j

structure Row (H V : Type) where
  key : Option H
  low : Set V
  high : Set V

def Row.val (r : Row H V) (x : Choice H) : Set V :=
  match r.key with
  | none => r.low
  | some h => if x h then r.high else r.low

def Network.step (N : Network V H) (T : V → Row H V) (x : Choice H) (v z : V) :=
  z = v ∨ ∃ w, N.arc x v w ∧ z ∈ (T w).val x

def Network.reads (N : Network V H) (T : V → Row H V) (v : V) (i : H) :=
  (T v).key = some i ∨ (∃ b, v = N.parent i b) ∨
  ∃ w, (N.tree v w ∨ ∃ h b, v = N.parent h b ∧ w = N.ret h) ∧ (T w).key = some i

def Network.checked (N : Network V H) (T : V → Row H V) :=
  ∀ v (x : Choice H), (∀ h, ¬N.reads T v h → x h = false) →
    ∀ z, z ∈ (T v).val x ↔ N.step T x v z

def zero (H : Type) : Choice H := fun _ => false

def oneAt [DecidableEq H] (i : H) : Choice H := fun h => decide (h = i)

def Network.sample [DecidableEq H] (N : Network V H) (v : V) (i : Option H) : Row H V :=
  ⟨i, {z | N.below (zero H) v z},
    {z | N.below (i.elim (zero H) oneAt) v z}⟩

def crosses (s t : Set V) :=
  ∃ a b c, a ∈ s ∧ a ∉ t ∧ b ∈ t ∧ b ∉ s ∧ c ∈ s ∧ c ∈ t

structure Pair (V : Type) where
  left : Set V
  right : Set V

def separates (p : Pair V) (s : Set V) :=
  (p.left ⊆ s ∧ ∀ t ∈ p.right, t ∉ s) ∨
  (p.right ⊆ s ∧ ∀ t ∈ p.left, t ∉ s)

def shows (T : V → Row H V) (p : Pair V) (x : Choice H) :=
  ∃ v, separates p ((T v).val x)

def exclusive (p q : Pair V) :=
  ∃ a b c d, a ∈ p.left ∧ b ∈ p.left ∧ c ∈ p.right ∧ d ∈ p.right ∧
    a ∈ q.left ∧ c ∈ q.left ∧ b ∈ q.right ∧ d ∈ q.right

def binaryOn (T : V → Row H V) (p : Pair V) :=
  ∀ x, ¬shows T p x → ∃ q, exclusive p q ∧ shows T q x

def depends (f : Choice H → Prop) (i : Option H) :=
  ∀ x y, (∀ h, i = some h → x h = y h) → (f x ↔ f y)

def cylinder (s : H → Bool → Prop) (x : Choice H) := ∀ i, s i (x i)

def Network.binary (N : Network V H) :=
  ∀ x v w, N.arc x v w → ∃ u, N.arc x v u ∧ ∀ t, N.arc x v t → t = w ∨ t = u

def Network.rooted (N : Network V H) :=
  ∀ x, ∃ r, ∀ z, N.below x r z

def Network.taxa (N : Network V H) (p : Pair V) :=
  (∀ a ∈ p.left, a ∉ p.right) ∧
    ∀ v, v ∈ p.left ∨ v ∈ p.right → ∀ x z, ¬N.arc x v z

def cuts (A B U : Set V) :=
  (∃ a ∈ A, a ∈ U) ∧ (∃ b ∈ B, b ∈ U) ∧ ¬A ⊆ U ∧ ¬B ⊆ U

def unary (f : Choice H → Prop) :=
  (∀ x, f x) ∨ (∀ x, ¬f x) ∨ ∃ h d, ∀ z, f z ↔ z h = d

def active [DecidableEq H] (f : Choice H → Prop) :=
  f (zero H) ∨ ∃ h, f (oneAt h)

def allows [DecidableEq H] (f : Choice H → Prop) (h : H) (b : Bool) :=
  (f (zero H) ∨ f (oneAt h)) → (if b then f (oneAt h) else f (zero H))

def permits [DecidableEq H] {I : Type} (F : I → Choice H → Prop) (h : H) (b : Bool) :=
  ∀ i, allows (F i) h b

def rankedMin {A : Type} (F : A → Prop) (cost : A → ℝ) (w : A) :=
  F w ∧ ∀ u, F u → cost w ≤ cost u

open scoped Classical in
noncomputable def mass [DecidableEq H] [Fintype H] (f : Choice H → Prop) (p : H → Bool → ℝ) :=
  ∑ x : Choice H, if f x then ∏ h, p h (x h) else 0

open scoped Classical in
noncomputable def factor [DecidableEq H] [Fintype H] {I : Type} (F : I → Choice H → Prop)
    (p : H → Bool → ℝ) :=
  if ∀ i, active (F i) then
    ∏ h, ∑ b : Bool, if permits F h b then p h b else 0
  else 0

def Network.meets (N : Network V H) (x : Choice H) (h : H) (v : V) :=
  ∀ b, N.below x v (N.parent h b)

/-- The split vertex and both directed branches to a reticulation,
described by appending its two parent arcs to paths in a switching. -/
def Network.onCycle (N : Network V H) (v : V) (h : H) :=
  v = N.ret h ∨ ∃ x a, N.meets x h a ∧
    (∀ w, N.meets x h w → N.rank a ≤ N.rank w) ∧
    N.below x a v ∧ ∃ b, N.below x v (N.parent h b)

def Network.separate (N : Network V H) :=
  ∀ v i j, N.onCycle v i → N.onCycle v j → i = j

def Network.displays (N : Network V H) (p : Pair V) (x : Choice H) :=
  ∃ v, separates p {z | N.below x v z}

end ConstrainedSearch
