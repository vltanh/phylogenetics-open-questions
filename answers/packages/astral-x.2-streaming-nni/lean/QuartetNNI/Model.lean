module

public import Mathlib

public section

open scoped BigOperators Matrix
open Matrix

namespace QuartetNNI

inductive Rooted (X : Type*) where
  | leaf (a : X)
  | fork (left right : Rooted X)

variable {X : Type*} [DecidableEq X]

def tips : Rooted X → Finset X
  | .leaf a => {a}
  | .fork a b => tips a ∪ tips b

def distinctTips : Rooted X → Prop
  | .leaf _ => True
  | .fork a b => distinctTips a ∧ distinctTips b ∧ Disjoint (tips a) (tips b)

def prune (q : Finset X) : Rooted X → Option (Rooted X)
  | .leaf a => if a ∈ q then some (.leaf a) else none
  | .fork a b =>
      match prune q a, prune q b with
      | none, t | t, none => t
      | some l, some r => some (.fork l r)

def cherries : Rooted X → Finset (Finset X)
  | .leaf _ => ∅
  | .fork (.leaf a) (.leaf b) => {{a, b}}
  | .fork l r => cherries l ∪ cherries r

def resolution (q : Finset X) (t : Rooted X) : Finset (Finset X) :=
  match prune q t with
  | none => ∅
  | some u => (cherries u).biUnion (fun a => {a, q \ a})

structure Frame (X : Type*) where
  a : Rooted X
  b : Rooted X
  c : Rooted X
  d : Rooted X

def current (f : Frame X) : Rooted X :=
  .fork (.fork f.a f.b) (.fork f.c f.d)

def alternate (f : Frame X) (j : Bool) : Rooted X :=
  if j then .fork (.fork f.a f.d) (.fork f.b f.c)
  else .fork (.fork f.a f.c) (.fork f.b f.d)

def rainbow (f : Frame X) (q : Finset X) : Prop :=
  (q ∩ tips f.a).card = 1 ∧ (q ∩ tips f.b).card = 1 ∧
  (q ∩ tips f.c).card = 1 ∧ (q ∩ tips f.d).card = 1

noncomputable def support (genes : List (Rooted X)) (pool : Finset (Finset X))
    (t : Rooted X) : ℤ := by
  classical
  exact (genes.map (fun g => ∑ q ∈ pool,
    if q.card = 4 ∧ q ⊆ tips g ∧ resolution q g = resolution q t then (1 : ℤ) else 0)).sum

noncomputable def localSupport (genes : List (Rooted X)) (pool : Finset (Finset X))
    (f : Frame X) (t : Rooted X) : ℤ := by
  classical
  exact support genes (pool.filter (rainbow f)) t

def heightVertex (sizes : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, 2 * sizes i ≤ sizes (i+1)

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def mateMatrix (join : A → A → Option A) (s : A → ℕ) : Matrix A A ℕ :=
  fun out x => ∑ y, if join x y = some out then s y else 0

noncomputable def combine (join : A → A → Option A) (l r : A → ℕ) : A → ℕ :=
  fun out => ∑ x, ∑ y, if join x y = some out then l x * r y else 0

end QuartetNNI
