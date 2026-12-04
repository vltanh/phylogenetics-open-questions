module

public import Mathlib

/-! A graph is simple and has vertex set the first G.order natural numbers.
Each displayed tree of the constructed network is encoded by its labelled leaf clusters.
The final two claims give the exact count and the recovery of the graph coefficients. -/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace DisplayCount

structure Graph where
  order : ℕ
  edges : Finset (ℕ × ℕ)

def Graph.Valid (G : Graph) : Prop :=
  0 < G.order ∧ ∀ e ∈ G.edges, e.1 < e.2 ∧ e.2 < G.order

def Graph.degree (G : Graph) (v : ℕ) : ℕ :=
  (G.edges.filter fun e => e.1 = v ∨ e.2 = v).card

def Graph.Fits (G : Graph) (K : ℕ) : Prop :=
  2 ≤ K ∧ ∀ v ∈ Finset.range G.order, G.degree v < K

inductive Connector where
  | edge (v w : ℕ)
  | padding (v i : ℕ)
  deriving DecidableEq

def Connector.first (c : Connector) : ℕ :=
  match c with
  | .edge v _ => v
  | .padding v _ => v

def Connector.secondVertex (c : Connector) : Option ℕ :=
  match c with
  | .edge _ w => some w
  | .padding _ _ => none

noncomputable def Graph.edgeConnectors (G : Graph) : List Connector :=
  G.edges.toList.map fun e => .edge e.1 e.2

def Graph.paddingFor (G : Graph) (K v : ℕ) : List Connector :=
  (List.range (K - 1 - G.degree v)).map fun i => .padding v i

noncomputable def Graph.pads (G : Graph) (K : ℕ) : List Connector :=
  (List.range G.order).flatMap (G.paddingFor K)

noncomputable def Graph.connectors (G : Graph) (K : ℕ) : Finset Connector :=
  (G.edgeConnectors ++ G.pads K).toFinset

noncomputable def Graph.spineConnectors (G : Graph) (K v : ℕ) : List Connector :=
  (G.edgeConnectors.filter fun c => c.first == v || c.secondVertex == some v) ++
    G.paddingFor K v

inductive Node where
  | scaffold (i : ℕ)
  | spine (v i : ℕ)
  | privateRoot (c : Connector)
  | anchor (v : ℕ)
  | privateAnchor (c : Connector)
  | localReticulation (v : ℕ)
  | localTip (v : ℕ)
  | connectorReticulation (c : Connector)
  | connectorTip (c : Connector)
  deriving DecidableEq

abbrev Arc := Node × Node
abbrev Arcs := Finset Arc
abbrev Hierarchy := Finset (Finset Node)

def scaffold (i : ℕ) : List Node → List Arc
  | [] => []
  | [_] => []
  | [a, b] => [(.scaffold i, a), (.scaffold i, b)]
  | a :: b :: c :: tail =>
    (.scaffold i, a) :: (.scaffold i, .scaffold (i + 1)) ::
      scaffold (i + 1) (b :: c :: tail)

def retainArcs {α : Type} [DecidableEq α] (σ : Option (Finset α))
    (item : α) (first second child : Node) : List Arc :=
  match σ with
  | none => [(first, child), (second, child)]
  | some choice => [(if item ∈ choice then second else first, child)]

noncomputable def connectorArcs (G : Graph) (K : ℕ) (σ : Option (Finset Connector))
    (c : Connector) : List Arc :=
  let first := Node.spine c.first ((G.spineConnectors K c.first).idxOf c + 1)
  let second := match c.secondVertex with
    | some v => Node.spine v ((G.spineConnectors K v).idxOf c + 1)
    | none => Node.privateRoot c
  retainArcs σ c first second (.connectorReticulation c) ++
    [(.connectorReticulation c, .connectorTip c)]

noncomputable def graftArcs (G : Graph) (K : ℕ) (localChoice : Option (Finset ℕ))
    (connectorChoice : Option (Finset Connector)) : Arcs :=
  let vertexIds := List.range G.order
  let pads := G.pads K
  let slots := vertexIds.map (fun v => Node.spine v 0) ++ pads.map Node.privateRoot
  let mainBranches := vertexIds.flatMap fun v =>
    ((List.range K).map fun i => (Node.spine v i, Node.spine v (i + 1))) ++
    [(.spine v K, .anchor v), (.localReticulation v, .localTip v)] ++
    retainArcs localChoice v (.spine v 0) (.spine v K) (.localReticulation v)
  let sideBranches := pads.map fun c => (Node.privateRoot c, Node.privateAnchor c)
  let connectors := (G.edgeConnectors ++ pads).flatMap
    (connectorArcs G K connectorChoice)
  (scaffold 0 slots ++ mainBranches ++ sideBranches ++ connectors).toFinset

def Arcs.nodes (A : Arcs) : Finset Node :=
  (A.image Prod.fst) ∪ (A.image Prod.snd)

def Arcs.inDegree (A : Arcs) (v : Node) : ℕ :=
  (A.filter fun e => e.2 = v).card

def Arcs.outDegree (A : Arcs) (v : Node) : ℕ :=
  (A.filter fun e => e.1 = v).card

def Arcs.Rel (A : Arcs) (u v : Node) : Prop := (u, v) ∈ A

def Arcs.RootedBinaryTreeChild (A : Arcs) (r : Node) : Prop :=
  r ∈ A.nodes ∧ A.inDegree r = 0 ∧ A.outDegree r = 2 ∧
  (∀ v, ¬ Relation.TransGen A.Rel v v) ∧
  (∀ v ∈ A.nodes, v ≠ r →
    (A.inDegree v = 1 ∧ (A.outDegree v = 0 ∨ A.outDegree v = 2)) ∨
    (A.inDegree v = 2 ∧ A.outDegree v = 1)) ∧
  (∀ v ∈ A.nodes, A.outDegree v ≠ 0 → ∃ w, A.Rel v w ∧ A.inDegree w = 1)

def Arcs.TriangleFree (A : Arcs) : Prop :=
  ∀ u v w, u ≠ v → v ≠ w → u ≠ w →
    (A.Rel u v ∨ A.Rel v u) → (A.Rel v w ∨ A.Rel w v) →
    ¬ (A.Rel u w ∨ A.Rel w u)

def Arcs.Shortcut (A : Arcs) (u v : Node) : Prop :=
  A.Rel u v ∧ Relation.TransGen (A.erase (u, v)).Rel u v

noncomputable def Arcs.hierarchy (A : Arcs) : Hierarchy := by
  classical
  exact A.nodes.image fun u => A.nodes.filter fun v =>
    A.outDegree v = 0 ∧ Relation.ReflTransGen A.Rel u v

noncomputable def displayedTree (G : Graph) (K : ℕ) (localChoice : Finset ℕ)
    (σ : Finset Connector) : Hierarchy :=
  (graftArcs G K (some localChoice) (some σ)).hierarchy

def nearBranch (c : Connector) : Node := .spine c.first 0

def farBranch (c : Connector) : Node :=
  match c.secondVertex with
  | some w => .spine w 0
  | none => .privateRoot c

def EmptySpine (G : Graph) (K : ℕ) (σ : Finset Connector) (v : ℕ) : Prop :=
  ∀ c ∈ G.connectors K, (if c ∈ σ then farBranch c else nearBranch c) ≠ .spine v 0

noncomputable def displayFiber (G : Graph) (K : ℕ) (σ : Finset Connector) :
    Finset Hierarchy :=
  (Finset.range G.order).powerset.image fun localChoice =>
    displayedTree G K localChoice σ

noncomputable def displayCount (G : Graph) (K : ℕ) : ℕ :=
  ((G.connectors K).powerset.biUnion (displayFiber G K)).card

def Independent (G : Graph) (W : Finset ℕ) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ W → e.2 ∉ W

noncomputable def independentSets (G : Graph) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range G.order).powerset.filter (Independent G)

noncomputable def independencePolynomial (G : Graph) (x : ℚ) : ℚ :=
  ∑ W ∈ independentSets G, x ^ W.card

noncomputable def coefficients (G : Graph) : List ℤ :=
  (List.range (G.order + 1)).map fun j =>
    ((independentSets G).filter fun W => W.card = j).card

def centered (B Z : ℤ) : ℤ := (Z + B / 2) % B - B / 2

def decode (B Z : ℤ) : ℕ → List ℤ
  | 0 => [centered B Z]
  | j + 1 =>
    decode B ((Z - centered B Z) / B) j ++ [(-1 : ℤ) ^ (j + 1) * centered B Z]

end DisplayCount

namespace DisplayCountChallenge

open DisplayCount

/-- Lemma 2, graph and triangle requirements of the explicit reduction. -/
theorem graft_is_binary_tree_child (G : Graph) (K : ℕ)
    (hG : G.Valid) (hK : G.Fits K) :
    let A := graftArcs G K none none
    A.RootedBinaryTreeChild (.scaffold 0) ∧ A.TriangleFree ∧
      (∀ r ∈ A.nodes, A.inDegree r = 2 → ∀ v, A.Rel r v → A.outDegree v = 0) := by
  sorry

/-- The shortcut part of Lemma 2, used to identify weakening sets. -/
theorem shortcuts_are_local (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (u v : Node) :
    (graftArcs G K none none).Shortcut u v ↔
      ∃ i ∈ Finset.range G.order, u = .spine i 0 ∧ v = .localReticulation i := by
  sorry

/-- Lemma 3, equality of the displayed trees in terms of the two kinds of choices. -/
theorem same_tree_iff (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (l₁ l₂ : Finset ℕ) (σ₁ σ₂ : Finset Connector)
    (hl₁ : l₁ ⊆ Finset.range G.order) (hl₂ : l₂ ⊆ Finset.range G.order)
    (hσ₁ : σ₁ ⊆ G.connectors K) (hσ₂ : σ₂ ⊆ G.connectors K) :
    displayedTree G K l₁ σ₁ = displayedTree G K l₂ σ₂ ↔
      σ₁ = σ₂ ∧
        ∀ v ∈ Finset.range G.order, ¬ EmptySpine G K σ₁ v → (v ∈ l₁ ↔ v ∈ l₂) := by
  sorry

/-- The product of the one- or two-choice factors in a fixed fiber. -/
theorem switching_fiber_size (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (σ : Finset Connector) (hσ : σ ⊆ G.connectors K) :
    (displayFiber G K σ).card =
      ∏ v ∈ Finset.range G.order, (if ((G.connectors K).filter fun c =>
        (if c ∈ σ then farBranch c else nearBranch c) = .spine v 0).Nonempty
        then 2 else 1) := by
  sorry

/-- Theorem 4, counting canonical displayed trees with the independence polynomial. -/
theorem independence_polynomial_identity (G : Graph) (K : ℕ)
    (hG : G.Valid) (hK : G.Fits K) :
    (displayCount G K : ℚ) =
      (2 : ℚ) ^ (G.order + (G.connectors K).card) *
        independencePolynomial G (-1 / (2 : ℚ) ^ K) := by
  sorry

/-- The reduction in Theorem 1 recovers all coefficients from one exact count. -/
theorem one_query_recovers_coefficients (G : Graph) (hG : G.Valid) :
    let K := G.order + 2
    let B : ℤ := 2 ^ K
    let Z := B ^ G.order * (displayCount G K : ℤ) / 2 ^ (G.order + (G.connectors K).card)
    decode B Z G.order = coefficients G := by
  sorry

end DisplayCountChallenge
