import Mathlib

namespace FixedTreeParsimonyChallenge

inductive Tree where
  | leaf (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq

abbrev Address := List Bool
abbrev Vertex := Address ⊕ ℕ
abbrev Arc := Vertex × Vertex
abbrev Alignment := List (ℕ → Bool)

def leafLabels : Tree → List ℕ
  | .leaf x => [x]
  | .fork l r => leafLabels l ++ leafLabels r

def onTaxa (t : Tree) (n : ℕ) : Prop :=
  (leafLabels t).Nodup ∧ (leafLabels t).toFinset = Finset.range n

def addresses : Tree → Finset Address
  | .leaf _ => {[]}
  | .fork l r =>
    {[]} ∪ (addresses l).image (false :: ·) ∪ (addresses r).image (true :: ·)

def treeLabel : Tree → Address → Option ℕ
  | .leaf x, [] => some x
  | .fork l _, false :: rest => treeLabel l rest
  | .fork _ r, true :: rest => treeLabel r rest
  | _, _ => none

def treeArcs (t : Tree) : Finset (Address × Address) :=
  ((addresses t).product (addresses t)).filter fun (u, v) =>
    v = u ++ [false] ∨ v = u ++ [true]

def directedPath (a : Finset Arc) (u v : Vertex) (p : List Vertex) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧
    2 ≤ p.length ∧ p.IsChain fun x y => (x, y) ∈ a

def internalVertices (p : List Vertex) : Finset Vertex :=
  ((p.drop 1).take (p.length - 2)).toFinset

def usesArc (p : List Vertex) (e : Arc) : Prop :=
  e ∈ p.zip (p.drop 1)

/-- Paths subdivide precisely the edges of a rooted tree, with the same observed taxa. -/
def Subdivision (t : Tree) (vs : Finset Vertex) (a : Finset Arc)
    (root : Vertex) (lab : Vertex → Option ℕ) : Prop :=
  ∃ embed : Address → Vertex, ∃ path : (Address × Address) → List Vertex,
    embed [] = root ∧
    Set.InjOn embed (addresses t : Set Address) ∧
    (∀ u ∈ addresses t, embed u ∈ vs ∧ lab (embed u) = treeLabel t u) ∧
    (∀ e ∈ treeArcs t,
      directedPath a (embed e.1) (embed e.2) (path e) ∧
      ∀ v ∈ internalVertices (path e), v ∈ vs ∧ lab v = none ∧
        ∀ u ∈ addresses t, embed u ≠ v) ∧
    (∀ e ∈ treeArcs t, ∀ f ∈ treeArcs t, e ≠ f →
      Disjoint (internalVertices (path e)) (internalVertices (path f))) ∧
    (∀ e ∈ a, ∃ f ∈ treeArcs t, usesArc (path f) e) ∧
    (∀ v ∈ vs, (∃ u ∈ addresses t, embed u = v) ∨
      ∃ e ∈ treeArcs t, v ∈ internalVertices (path e))

def paddedTaxon (n x : ℕ) : ℕ := n + x - 1

def sideTaxa (n : ℕ) : List ℕ := (List.range (n - 1)).map (· + 1)

def paddedCaterpillar (n : ℕ) : Tree :=
  (sideTaxa n).foldr
    (fun x rest => .fork (.fork (.leaf x) (.leaf (paddedTaxon n x))) rest) (.leaf 0)

def addDummyBackbone (n : ℕ) (t : Tree) : Tree :=
  (sideTaxa n).foldr (fun x rest => .fork (.leaf (paddedTaxon n x)) rest) t

def pad (n : ℕ) (data : Alignment) : Alignment :=
  data.map fun site x => if x < n then site x else site 0

structure Augmentation where
  vertices : Finset Vertex
  root : Vertex
  labels : Vertex → Option ℕ
  vertical : Finset Arc
  transfers : Finset Arc

def Augmentation.arcs (g : Augmentation) : Finset Arc := g.vertical ∪ g.transfers

def inDegree (a : Finset Arc) (u : Vertex) : ℕ :=
  (a.filter (fun e => e.2 = u)).card

def outDegree (a : Finset Arc) (u : Vertex) : ℕ :=
  (a.filter (fun e => e.1 = u)).card

def Augmentation.valid (g : Augmentation) (base : Tree) (budget : ℕ) : Prop :=
  Subdivision base g.vertices g.vertical g.root g.labels ∧
  g.transfers.card ≤ budget ∧ Disjoint g.vertical g.transfers ∧
  (∀ e ∈ g.transfers, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices ∧
    inDegree g.vertical e.1 = 1 ∧ outDegree g.vertical e.1 = 1 ∧
    inDegree g.vertical e.2 = 1 ∧ outDegree g.vertical e.2 = 1 ∧
    ∀ f ∈ g.transfers, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
  (∃ rank : Vertex → ℕ, ∀ e ∈ g.arcs, rank e.1 < rank e.2) ∧
  (∃ time : Vertex → ℕ,
    (∀ e ∈ g.vertical, time e.1 < time e.2) ∧
    (∀ e ∈ g.transfers, time e.1 = time e.2)) ∧
  (∃ time : Vertex → ℕ, ∀ e ∈ g.arcs,
    if inDegree g.arcs e.2 = 2 then time e.1 = time e.2 else time e.1 < time e.2)

def Augmentation.isSwitching (g : Augmentation) (a : Finset Arc) : Prop :=
  a ⊆ g.arcs ∧ ∀ v ∈ g.vertices, v ≠ g.root → inDegree a v = 1

def Augmentation.takeTransfers (g : Augmentation) : Finset Arc :=
  g.transfers ∪ g.vertical.filter fun e => ∀ f ∈ g.transfers, f.2 ≠ e.2

def changes (a : Finset Arc) (state : Vertex → Bool) : ℕ :=
  (a.filter fun e => state e.1 ≠ state e.2).card

def FitsBlock (a : Finset Arc) (vs : Finset Vertex) (labels : Vertex → Option ℕ)
    (data : Alignment) (threshold : ℕ) : Prop :=
  ∃ state : Fin data.length → Vertex → Bool,
    (∀ i v, v ∈ vs → ∀ x, labels v = some x → state i v = (data.get i) x) ∧
    (∑ i : Fin data.length, changes a (state i)) ≤ threshold

def CodedTreeScoreAtMost (t : Tree) (data : Alignment) (threshold : ℕ) : Prop :=
  FitsBlock ((treeArcs t).image fun e => (Sum.inl e.1, Sum.inl e.2))
    ((addresses t).image Sum.inl)
    (fun v => v.elim (treeLabel t) (fun _ => none)) data threshold

def TreeDecision (n : ℕ) (data : Alignment) (threshold : ℕ) : Prop :=
  ∃ t : Tree, onTaxa t n ∧ CodedTreeScoreAtMost t data threshold

def AugmentationDecision (base : Tree) (budget : ℕ)
    (data : Alignment) (threshold : ℕ) : Prop :=
  ∃ g : Augmentation, g.valid base budget ∧
    ∃ a : Finset Arc, g.isSwitching a ∧ FitsBlock a g.vertices g.labels data threshold

/-- Conditional score of an endpoint given the state at the glued vertex. -/
def attachCost (f : Bool → ℕ) (b : Bool) : ℕ :=
  min (f false + (if b = false then 0 else 1))
      (f true + (if b = true then 0 else 1))

def threeComponentCost (left right moved : Bool → ℕ) : ℕ :=
  min (attachCost left false + attachCost right false + attachCost moved false)
      (attachCost left true + attachCost right true + attachCost moved true)

/-- The ancestor-first construction realizes a target using all inserted transfer arcs. -/
theorem temporal_graft {n : ℕ} (hn : 2 ≤ n) (target : Tree) (ht : onTaxa target n) :
    ∃ g : Augmentation, g.valid (paddedCaterpillar n) (n - 1) ∧
      g.transfers.card = n - 1 ∧ g.isSwitching g.takeTransfers ∧
      Subdivision (addDummyBackbone n target) g.vertices
        g.takeTransfers g.root g.labels := by
  sorry

/-- The reduction keeps the original decision threshold for an all-column block. -/
theorem single_block_reduction {n : ℕ} (hn : 2 ≤ n)
    (data : Alignment) (threshold : ℕ) :
    TreeDecision n data threshold ↔
      AugmentationDecision (paddedCaterpillar n) (n - 1) (pad n data) threshold := by
  sorry

/-- Three conditional component minima give exactly the optimized graft-site cost. -/
theorem three_component_cost (left right moved : Bool → ℕ) (threshold : ℕ) :
    threeComponentCost left right moved ≤ threshold ↔
    ∃ b x y z : Bool,
      left x + right y + moved z +
      (if x = b then 0 else 1) + (if y = b then 0 else 1) +
      (if z = b then 0 else 1) ≤ threshold := by
  sorry

end FixedTreeParsimonyChallenge
