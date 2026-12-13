module

public import Mathlib

/-! A binary unrooted tree is displayed by splitting a single actual edge into
two rooted components. A TBR neighbor reconnects the same cut components
at new positions on one or both sides. The independent edge flips use a
uniform root bit and a common probability at most one percent.
The two targets give the expected Fitch-score gap for one neighbor and
the probability that any one-move competitor ties or wins on independent sites. -/

@[expose] public section

namespace UniformTBR

inductive Tree (X : Type) where
  | leaf : X → UniformTBR.Tree X
  | fork : UniformTBR.Tree X → UniformTBR.Tree X → UniformTBR.Tree X

def Tree.leaves {X : Type} : UniformTBR.Tree X → List X
  | .leaf i => [i]
  | .fork l r => l.leaves ++ r.leaves

def Tree.clusters {X : Type} : UniformTBR.Tree X → List (List X)
  | .leaf i => [[i]]
  | .fork l r => (l.leaves ++ r.leaves) :: (l.clusters ++ r.clusters)

/-- The rooted binary display has an artificial root on an edge of the unrooted tree. -/
structure Topology (n : ℕ) where
  left : UniformTBR.Tree (Fin n)
  right : UniformTBR.Tree (Fin n)
  distinct : (left.leaves ++ right.leaves).Nodup
  covers : ∀ i : Fin n, i ∈ left.leaves ++ right.leaves

def Topology.display {n : ℕ} (T : Topology n) : UniformTBR.Tree (Fin n) :=
  .fork T.left T.right

def displaysSplit {n : ℕ} (left right : UniformTBR.Tree (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ C ∈ left.clusters ++ right.clusters, C.toFinset = S ∨ C.toFinset = Sᶜ

def Topology.sameSplits {n : ℕ} (T U : Topology n) : Prop :=
  ∀ S, displaysSplit T.left T.right S ↔ displaysSplit U.left U.right S

inductive Message where
  | singleton : Bool → Message
  | ambiguous : Message
  deriving DecidableEq

def disjoint : Message → Message → Bool
  | .singleton a, .singleton b => a != b
  | _, _ => false

def combine : Message → Message → Message
  | .ambiguous, b => b
  | a, .ambiguous => a
  | .singleton a, .singleton b =>
      if a = b then .singleton a else .ambiguous

def fitch {X : Type} (χ : X → Bool) : UniformTBR.Tree X → ℕ × Message
  | .leaf i => (0, .singleton (χ i))
  | .fork l r =>
      let (cl, fl) := fitch χ l
      let (cr, fr) := fitch χ r
      (cl + cr + (if disjoint fl fr then 1 else 0), combine fl fr)

def score {X : Type} (χ : X → Bool) (l r : UniformTBR.Tree X) : ℕ :=
  (fitch χ (.fork l r)).1

/-- Minimum number of disagreements with the root prescribed.
An impossible leaf-state assignment has infinite cost. -/
def rootCost {X : Type} (χ : X → Bool) : UniformTBR.Tree X → Bool → WithTop ℕ
  | .leaf i, s => if χ i = s then 0 else ⊤
  | .fork l r, s =>
      min (rootCost χ l s) (rootCost χ l (!s) + 1) +
      min (rootCost χ r s) (rootCost χ r (!s) + 1)

/-- Ordered fringe trees encountered along a simple path, from the first to the last vertex. -/
def along {X : Type} (fringe : List (UniformTBR.Tree X)) (terminal : UniformTBR.Tree X) : UniformTBR.Tree X :=
  fringe.foldr Tree.fork terminal

/-- One component of a cut, recorded at both attachment points. If moved, the first
fringe branches from the old endpoint. The list branches at the strictly interior path
vertices. The final two trees branch at the near endpoint of the new edge. -/
inductive Side (X : Type) where
  | stationary : UniformTBR.Tree X → Side X
  | moved : UniformTBR.Tree X → List (UniformTBR.Tree X) → UniformTBR.Tree X → UniformTBR.Tree X → Side X

def Side.original {X : Type} : Side X → UniformTBR.Tree X
  | .stationary t => t
  | .moved outer fringe off far => .fork outer (along fringe (.fork off far))

def Side.rival {X : Type} : Side X → UniformTBR.Tree X
  | .stationary t => t
  | .moved outer fringe off far => .fork far (.fork off (along fringe.reverse outer))

def Side.movedEndpoint {X : Type} : Side X → Bool
  | .stationary _ => false
  | .moved _ _ _ _ => true

def TBRNeighbor {n : ℕ} (T U : Topology n) : Prop :=
  ¬ T.sameSplits U ∧
    ∃ l r : Side (Fin n),
      (l.movedEndpoint = true ∨ r.movedEndpoint = true) ∧
      (∀ S, displaysSplit T.left T.right S ↔ displaysSplit l.original r.original S) ∧
      (∀ S, displaysSplit U.left U.right S ↔ displaysSplit l.rival r.rival S) ∧
      (l.original.leaves ++ r.original.leaves).Nodup ∧
      (∀ i : Fin n, i ∈ l.original.leaves ++ r.original.leaves)

/-- Finite weighted lists keep a separate atom for each outcome of the edge flips. -/
abbrev Dist (A : Type) := List (A × ℝ)

noncomputable def atom {A : Type} (a : A) : Dist A := [(a, 1)]

noncomputable def mix {A B : Type} (d : Dist A) (f : A → Dist B) : Dist B :=
  d.flatMap fun (a, w) => (f a).map fun (b, v) => (b, w * v)

noncomputable def mean {A : Type} (d : Dist A) (f : A → ℝ) : ℝ :=
  (d.map fun (a, w) => w * f a).sum

noncomputable def mass {A : Type} (d : Dist A) (P : A → Prop) : ℝ := by
  classical
  exact mean d (fun a => if P a then 1 else 0)

noncomputable def transmit (p : ℝ) (s : Bool) : Dist Bool := [(s, 1 - p), (!s, p)]

abbrev Pattern (X : Type) := List (X × Bool)

def value {X : Type} [DecidableEq X] (χ : Pattern X) (i : X) : Bool :=
  ((χ.find? fun x => x.1 == i).map Prod.snd).getD false

/-- Generate only the leaves, conditional on the state at the actual root. -/
noncomputable def conditional {X : Type} (p : ℝ) : UniformTBR.Tree X → Bool → Dist (Pattern X)
  | .leaf i, s => atom [(i, s)]
  | .fork l r, s =>
    mix (transmit p s) fun a =>
      mix (conditional p l a) fun xs =>
        mix (transmit p s) fun b =>
          mix (conditional p r b) fun ys => atom (xs ++ ys)

noncomputable def characterLaw {X : Type} (p : ℝ) (l r : UniformTBR.Tree X) : Dist (Pattern X) :=
  mix [(false, (1 : ℝ) / 2), (true, (1 : ℝ) / 2)] fun a =>
    mix (transmit p a) fun b =>
      mix (conditional p l a) fun xs =>
        mix (conditional p r b) fun ys => atom (xs ++ ys)

noncomputable def replicate {A : Type} (d : Dist A) : ℕ → Dist (List A)
  | 0 => atom []
  | m + 1 => mix d fun a => mix (replicate d m) fun as => atom (a :: as)

def total {n : ℕ} (T : Topology n) (data : List (Pattern (Fin n))) : ℕ :=
  (data.map fun χ => score (value χ) T.left T.right).sum

end UniformTBR

open UniformTBR

namespace UniformTBRChallenge

/-- Section 2, the Fitch score realizes the minimum over internal root states. -/
theorem scoreCostBridge {n : ℕ} (l r : UniformTBR.Tree (Fin n)) (χ : Fin n → Bool) :
    (score χ l r : WithTop ℕ) =
      min (rootCost χ (.fork l r) false) (rootCost χ (.fork l r) true) := by
  sorry

/-- Theorem 1, population margin for each distinct one-move rival. -/
theorem populationMargin {n : ℕ} (T U : Topology n) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100)
    (neighbor : TBRNeighbor T U) :
    2 * p / 5 ≤ mean (characterLaw p T.left T.right) (fun χ =>
      (score (value χ) U.left U.right : ℝ) - score (value χ) T.left T.right) := by
  sorry

/-- Theorem 1, probability of any one-move rival tying or beating the generating tree. -/
theorem simultaneousMargin {n : ℕ} (T : Topology n) (m : ℕ) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100) :
    mass (replicate (characterLaw p T.left T.right) m)
      (fun data => ∃ U : Topology n, TBRNeighbor T U ∧ total U data ≤ total T data)
      ≤ 16 * (n : ℝ)^3 * Real.exp (-(m : ℝ) * p / 100) := by
  sorry

end UniformTBRChallenge
