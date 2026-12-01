import Mathlib

set_option autoImplicit false

namespace SuccinctGDL

abbrev Path := List Bool

/-- `Below a b`: vertex `a` descends from vertex `b`. Species are binary paths. -/
def Below (a b : Path) : Prop := ∃ t, a = b ++ t

def up (a : Path) : Path := a.reverse.tail.reverse

/-- The two gene children occupy different daughter branches of `s`. -/
def Separated (s a b : Path) : Prop :=
  (Below a (s ++ [false]) ∧ Below b (s ++ [true])) ∨
  (Below a (s ++ [true]) ∧ Below b (s ++ [false]))

/-- A finite binary species tree, represented by its prefix-closed vertex paths. -/
structure Species where
  vertices : Finset Path
  parent_mem : ∀ p b, p ++ [b] ∈ vertices → p ∈ vertices

/-- Explicit binary gene topology with a topological numbering. The root's parent
is itself; every other vertex is one of its parent's two children. -/
structure Gene (n : ℕ) where
  root : Fin n
  internal : Finset (Fin n)
  parent : Fin n → Fin n
  left : Fin n → Fin n
  right : Fin n → Fin n
  root_parent : parent root = root
  parent_left : ∀ v ∈ internal, parent (left v) = v
  parent_right : ∀ v ∈ internal, parent (right v) = v
  left_lt : ∀ v ∈ internal, v.val < (left v).val
  right_lt : ∀ v ∈ internal, v.val < (right v).val
  distinct : ∀ v ∈ internal, left v ≠ right v
  child_of_parent : ∀ v, v ≠ root →
    parent v ∈ internal ∧ (v = left (parent v) ∨ v = right (parent v))

namespace Gene

variable {n : ℕ}

def children (G : Gene n) (v : Fin n) : Finset (Fin n) :=
  if v ∈ G.internal then {G.left v, G.right v} else ∅

/-- Labels are specified only at leaves, but a total function is convenient. -/
def Reconciles (G : Gene n) (S : Species) (label f : Fin n → Path) : Prop :=
  (∀ v, f v ∈ S.vertices) ∧
  (∀ v, v ∉ G.internal → f v = label v) ∧
  (∀ v c, c ∈ G.children v → Below (f c) (f v))

/-- This is the path form of Wu--Zhang's D-i/D-ii rule; leaves cost zero. -/
noncomputable def duplication (G : Gene n) (f : Fin n → Path) (v : Fin n) : ℤ :=
  by
    classical
    exact if v ∈ G.internal ∧ ¬Separated (f v) (f (G.left v)) (f (G.right v)) then 1 else 0

noncomputable def score (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (v : Fin n) : ℤ :=
  (w v : ℤ) * G.duplication f v

noncomputable def cost (G : Gene n) (w : Fin n → ℕ) (f : Fin n → Path) : ℤ :=
  ∑ v, G.score w f v

def raised (f : Fin n → Path) (u : Fin n) : Fin n → Path :=
  Function.update f u (up (f u))

def CanRaise (G : Gene n) (f : Fin n → Path) (u : Fin n) : Prop :=
  u ∈ G.internal ∧ f u ≠ [] ∧
    (u = G.root ∨ Below (up (f u)) (f (G.parent u)))

def changedScores (G : Gene n) (u : Fin n) : Finset (Fin n) := {u, G.parent u}

noncomputable def increment (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (u : Fin n) : ℤ :=
  ∑ v ∈ G.changedScores u, (G.score w (raised f u) v - G.score w f v)

/-- Includes `u`, its parent, its sibling, and its children: at most five. -/
def scope (G : Gene n) (u : Fin n) : Finset (Fin n) :=
  insert u (insert (G.parent u) (G.children u ∪ G.children (G.parent u)))

/-- `none` is an infinite key, i.e. an illegal move. No budget occurs here. -/
noncomputable def key (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (u : Fin n) : Option ℤ :=
  by
    classical
    exact if G.CanRaise f u then some (G.increment w f u) else none

def AdmissibleKey (k : Option ℤ) (r : ℤ) : Prop :=
  ∃ d, k = some d ∧ d ≤ r

noncomputable def eligible (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (cursor : ℕ) (bound : ℤ) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun v => cursor ≤ v.val ∧
      AdmissibleKey (G.key w f v) (bound - G.cost w f)

/-- Point repairs used by the dynamic index, after any one-coordinate edit. -/
noncomputable def repairedKeys (G : Gene n) (w : Fin n → ℕ)
    (f g : Fin n → Path) (u : Fin n) : Fin n → Option ℤ :=
  fun v => if v ∈ G.scope u then G.key w g v else G.key w f v

def potential (f : Fin n → Path) : ℕ := ∑ v, (f v).length

end Gene

/-- The mathematical specification of the ordered index query. A cached segment
tree implements this specification; the finite filter is not the fast program. -/
noncomputable def querySet {n : ℕ} (keys : Fin n → Option ℤ)
    (cursor : ℕ) (remaining : ℤ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => cursor ≤ v.val ∧ Gene.AdmissibleKey (keys v) remaining

noncomputable def firstEligible {n : ℕ} (keys : Fin n → Option ℤ)
    (cursor : ℕ) (remaining : ℤ) : Option (Fin n) := by
  classical
  let s := querySet keys cursor remaining
  exact if h : s.Nonempty then some (s.min' h) else none

/-- An ordered forest. The incoming edge to a vertex has `repair` refreshed
keys per direction; the unique root of a complete traversal is assigned zero. -/
inductive VisitForest where
  | nil
  | cons (repair : ℕ) (children tail : VisitForest)
  deriving DecidableEq

namespace VisitForest

def nodes : VisitForest → ℕ
  | nil => 0
  | cons _ children tail => 1 + nodes children + nodes tail

def roots : VisitForest → ℕ
  | nil => 0
  | cons _ _ tail => 1 + roots tail

/-- One unsuccessful query per visited vertex; one successful query per child. -/
def queries : VisitForest → ℕ
  | nil => 0
  | cons _ children tail => 1 + roots children + queries children + queries tail

def repairs : VisitForest → ℕ
  | nil => 0
  | cons k children tail => k + repairs children + repairs tail

def Bounded : VisitForest → Prop
  | nil => True
  | cons k children tail => k ≤ 5 ∧ Bounded children ∧ Bounded tail

end VisitForest
end SuccinctGDL
