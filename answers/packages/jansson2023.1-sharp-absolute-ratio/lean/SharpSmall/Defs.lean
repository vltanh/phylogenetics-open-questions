module
public import Mathlib
@[expose] public section
namespace SharpSmall
open Finset
open scoped Classical BigOperators

-- Internal vertices are in topological order and the root is zero. A leaf is
-- represented by the index of its parent; different taxa remain distinct.
structure Skeleton where
  q : ℕ
  parent : ℕ → ℕ

def Skeleton.valid (S : Skeleton) := 0 < S.q ∧ ∀ i, 0 < i → i < S.q → S.parent i < i
def Skeleton.edge (S : Skeleton) (x y : ℕ) := 0 < y ∧ y < S.q ∧ S.parent y=x
def Skeleton.below (S : Skeleton) := Relation.ReflTransGen S.edge
noncomputable def children (S : Skeleton) (x : ℕ) := (range S.q).filter (fun y => decide (S.edge x y))
def resolves (S : Skeleton) (a b c : ℕ) :=
  ∃ v < S.q, S.below v a ∧ S.below v b ∧ ¬S.below v c

def simplex (S : Skeleton) (w : ℕ → ℝ) :=
  (∀ a < S.q, 0 ≤ w a) ∧ ∑ a ∈ range S.q, w a = 1
noncomputable def unresolved (S : Skeleton) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range S.q, ∑ b ∈ range S.q, ∑ c ∈ range S.q,
    if resolves S a b c ∨ resolves S b c a ∨ resolves S c a b then 0 else w a*w b*w c
noncomputable def capacity (S : Skeleton) (w : ℕ → ℝ) := (Real.sqrt (unresolved S w))⁻¹
noncomputable def capacities (q : ℕ) : Set ℝ :=
  {c | ∃ (S : Skeleton) (w : ℕ → ℝ), S.valid ∧ S.q ≤ q ∧ simplex S w ∧ capacity S w=c}

noncomputable def sharpC (q : ℕ) : ℝ :=
  if q%2=1 then (((q+1)/2 : ℕ) : ℝ) else (q/2 : ℕ)- (1:ℝ) + 3/Real.sqrt 5
noncomputable def ratio (q : ℕ) : ℝ := (1-(sharpC q)⁻¹^2)/3
noncomputable def unary (c : ℝ) := (2*c^2+1)/Real.sqrt (4*c^2+1)

def excess (u x : ℝ) := 3*x^2-(2+u)*x^3
def shapeExtremal (S : Skeleton) (q : ℕ) : Prop :=
  S.q=q ∧ (∀ i < S.q, (children S i).card ≤ 2) ∧
  ((range S.q).filter (fun i => (children S i).card=1)).card = (if q%2=0 then 1 else 0) ∧
  ∀ i < S.q, (children S i).card = 1 → ∀ j ∈ children S i, (children S j).card = 0

structure SmallTree extends Skeleton where
  leafParent : ℕ → ℕ

def Valid (T : SmallTree) (n q : ℕ) := T.q=q ∧ T.toSkeleton.valid ∧
  (∀ i < n, T.leafParent i < q) ∧
  ∀ j < q, 2 ≤ (children T.toSkeleton j).card + ((range n).filter (fun i => T.leafParent i=j)).card

abbrev Trip := ℕ × ℕ × ℕ
def profile (n : ℕ) : Finset Trip :=
  ((range n) ×ˢ ((range n) ×ˢ (range n))).filter
    (fun (a,b,c) => decide (a<b ∧ a≠c ∧ b≠c))
def display (T : SmallTree) (t : Trip) :=
  resolves T.toSkeleton (T.leafParent t.1) (T.leafParent t.2.1) (T.leafParent t.2.2)
noncomputable def resolved (T : SmallTree) (n : ℕ) := ((profile n).filter (display T)).card
noncomputable def full (n q : ℕ) := sSup {x | ∃ T, Valid T n q ∧ resolved T n=x}
noncomputable def fraction (n q : ℕ) : ℝ := (full n q : ℝ)/(3*n.choose 3)
noncomputable def weights (T : SmallTree) (w : Trip → ℚ) (n : ℕ) : ℚ :=
  ∑ t ∈ (profile n).filter (display T), w t
def childOK (a b : ℕ) := (a=1 ∧ b=0) ∨ (2 ≤ a ∧ 1 ≤ b ∧ b<a)
noncomputable def childValues (n q : ℕ) : Set ℕ :=
  {v | ∃ parts : List (ℕ × ℕ), (parts.map Prod.fst).sum=n ∧ (parts.map Prod.snd).sum=q-1 ∧
    (∀ p ∈ parts, p.1 < n ∧ childOK p.1 p.2) ∧
    (parts.map (fun p => full p.1 p.2 + p.1.choose 2*(n-p.1))).sum=v}

/-- Internal attachment skeletons after the reduction to unary and binary operations. -/
inductive ReducedSkeleton where
  | terminal
  | oneChild (child : ReducedSkeleton)
  | twoChildren (left right : ReducedSkeleton)

def ReducedSkeleton.nodes : ReducedSkeleton → ℕ
  | .terminal => 1
  | .oneChild t => t.nodes + 1
  | .twoChildren a b => a.nodes + b.nodes + 1

def ReducedSkeleton.terminals : ReducedSkeleton → ℕ
  | .terminal => 1
  | .oneChild t => t.terminals
  | .twoChildren a b => a.terminals + b.terminals

def ReducedSkeleton.unaryNodes : ReducedSkeleton → ℕ
  | .terminal => 0
  | .oneChild t => t.unaryNodes + 1
  | .twoChildren a b => a.unaryNodes + b.unaryNodes

noncomputable def ReducedSkeleton.capacity : ReducedSkeleton → ℝ
  | .terminal => 1
  | .oneChild t => unary t.capacity
  | .twoChildren a b => a.capacity + b.capacity

def reducedCapacities (q : ℕ) : Set ℝ :=
  {c | ∃ T : ReducedSkeleton, T.nodes ≤ q ∧ T.capacity = c}

def ReducedSkeleton.unaryAtTerminal : ReducedSkeleton → Prop
  | .terminal => True
  | .oneChild t => t = .terminal
  | .twoChildren a b => a.unaryAtTerminal ∧ b.unaryAtTerminal

end SharpSmall
