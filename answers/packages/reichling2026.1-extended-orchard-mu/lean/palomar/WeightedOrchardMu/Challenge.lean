module

public import Mathlib

@[expose] public section

namespace WeightedOrchardMu

open scoped BigOperators

structure Graph where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  taxa : Finset ℕ

def successors (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (v, w) ∈ g.arcs)

def parents (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (w, v) ∈ g.arcs)

def indegree (g : Graph) (v : ℕ) : ℕ := (parents g v).card
def outdegree (g : Graph) (v : ℕ) : ℕ := (successors g v).card

def paths (g : Graph) : ℕ → ℕ → ℕ → ℕ
  | 0, v, w => if v = w then 1 else 0
  | fuel + 1, v, w =>
      (if v = w then 1 else 0) +
      ∑ u ∈ successors g v, paths g fuel u w

def pathMultiplicity (g : Graph) (v w : ℕ) : ℕ :=
  paths g g.vertices.card v w

def reticulations (g : Graph) : Finset ℕ :=
  g.vertices.filter (fun v => 2 ≤ indegree g v)

def R (g : Graph) (v : ℕ) : ℕ :=
  ∑ r ∈ reticulations g, pathMultiplicity g v r

def W (g : Graph) (v : ℕ) : ℕ :=
  ∑ r ∈ reticulations g, (indegree g r - 1) * pathMultiplicity g v r

structure Row where
  leafCounts : List ℕ
  reticulationCount : ℕ
  weightedCount : ℕ
  rootChild : Bool

def row (g : Graph) (v : ℕ) : Row :=
  ⟨(g.taxa.sort (· ≤ ·)).map (pathMultiplicity g v),
   R g v, W g v, decide (0 < ((parents g v).filter (fun u => indegree g u = 0)).card)⟩

def encoding (g : Graph) : Multiset Row := g.vertices.val.map (row g)

def valid (g : Graph) : Prop :=
  (∀ e ∈ g.arcs, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices) ∧
  (∀ v ∈ g.vertices, pathMultiplicity g v v = 1) ∧
  g.taxa ⊆ g.vertices ∧
  (∃ root ∈ g.vertices, indegree g root = 0 ∧
    ((g.vertices = {root} ∧ g.taxa = {root} ∧ g.arcs = ∅) ∨
     (root ∉ g.taxa ∧ 2 ≤ outdegree g root ∧
      ∀ v ∈ g.vertices, v ≠ root →
        (v ∈ g.taxa ∧ indegree g v = 1 ∧ outdegree g v = 0) ∨
        (v ∉ g.taxa ∧ indegree g v = 1 ∧ outdegree g v = 2) ∨
        (v ∉ g.taxa ∧ 2 ≤ indegree g v ∧ outdegree g v = 1))))

def eraseVertex (g : Graph) (v : ℕ) : Graph :=
  ⟨g.vertices.erase v, g.arcs.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v), g.taxa.erase v⟩

def suppress (g : Graph) (v : ℕ) : Graph :=
  if outdegree g v = 1 ∧ indegree g v ≤ 1 then
    let after := eraseVertex g v
    { after with arcs := after.arcs ∪ ((parents g v).product (successors g v)) }
  else g

def legalReduction (g : Graph) (pair : ℕ × ℕ) (h : Graph) : Prop :=
  let b := pair.1
  let a := pair.2
  a ∈ g.taxa ∧ b ∈ g.taxa ∧ a ≠ b ∧
  ∃ p q, parents g a = {p} ∧ parents g b = {q} ∧
    ((p = q ∧ h = suppress (eraseVertex g b) p) ∨
     (p ≠ q ∧ indegree g p ≤ 1 ∧ 2 ≤ indegree g q ∧ (p, q) ∈ g.arcs ∧
      h = suppress (suppress {g with arcs := g.arcs.erase (p, q)} p) q))

inductive Complete : Graph → List (ℕ × ℕ) → Prop where
  | single {g : Graph} (h : ∃ a, g.vertices = {a} ∧ g.taxa = {a} ∧ g.arcs = ∅) :
      Complete g []
  | step {g h : Graph} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
      (move : legalReduction g p h) (finish : Complete h ps) : Complete g (p :: ps)

def Orchard (g : Graph) : Prop := ∃ ps, Complete g ps

def LabelIso (g h : Graph) : Prop :=
  ∃ f : {v // v ∈ g.vertices} ≃ {v // v ∈ h.vertices},
    (∀ i, i.val ∈ g.taxa → (f i).val = i.val) ∧
    ∀ u v, (u.val, v.val) ∈ g.arcs ↔ ((f u).val, (f v).val) ∈ h.arcs

end WeightedOrchardMu

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary fork has no charge. At a unary vertex the charge is the
original indegree minus one, including an incident external root arc. -/
structure Circuit (V : Type*) [Fintype V] [DecidableEq V] where
  child : V → Finset V
  charge : V → ℕ
  outside : V → ℕ
  rank : V → ℕ
  below (x y : V) : y ∈ child x → rank y < rank x
  degree (v : V) : #{u | v ∈ child u} + outside v = charge v + 1
  shape (v : V) :
    ((child v = ∅ ∨ (child v).card = 2) ∧ charge v = 0) ∨
    ((child v).card = 1 ∧ 0 < charge v)
  path : V → V → ℕ
  first (x t : V) : path x t =
    (if x = t then 1 else 0) + ∑ y ∈ child x, path y t
  last (x t : V) : path x t =
    (if x = t then 1 else 0) + ∑ y, if t ∈ child y then path x y else 0

namespace Circuit

variable (G : Circuit V)

def weight (v : V) : ℕ := ∑ u, G.path v u * G.charge u

def tips : Finset V := univ.filter fun v => G.child v = ∅

def closed (S : Finset V) : Prop := ∀ x ∈ S, G.child x ⊆ S

def port (S : Finset V) (x t : V) : ℕ :=
  (if x = t then 1 else 0) + ∑ y ∈ Sᶜ, if t ∈ G.child y then G.path x y else 0

def cost (S : Finset V) (x : V) : ℕ := ∑ y ∈ Sᶜ, G.path x y * G.charge y

def size (S : Finset V) (x : V) : ℕ := ∑ a ∈ S, G.port S x a

/-- A ready vertex has processed children, including one with no other
unprocessed parent. -/
def ready (S : Finset V) (p : V) : Prop :=
  p ∉ S ∧ G.child p ⊆ S ∧
    ∃ a ∈ G.child p, ∀ y ∉ S, a ∈ G.child y → y = p

inductive Order : Finset V → Prop
  | done : Order univ
  | step {S : Finset V} {p : V} : G.ready S p → Order (insert p S) → Order S

/-- A common indexing matches the leaf-labelled rows and external root incidences. -/
def Aligned (H : Circuit V) : Prop :=
  G.tips = H.tips ∧ G.outside = H.outside ∧ G.weight = H.weight ∧
  ∀ a ∈ G.tips, ∀ x, G.path x a = H.path x a

structure Known (H : Circuit V) (S : Finset V) : Prop where
  gc : G.closed S
  hc : H.closed S
  leaf : G.tips ⊆ S
  other : H.tips ⊆ S
  ext : G.outside = H.outside
  weights : G.weight = H.weight
  children (x : V) : x ∈ S → G.child x = H.child x
  charges (x : V) : x ∈ S → G.charge x = H.charge x
  columns (a : V) : a ∈ S → ∀ x, G.path x a = H.path x a

variable {I : Type*}

/-- A labelling covers precisely the terminal vertices. -/
abbrev Labelling (I : Type*) := I ≃ {a // a ∈ G.tips}

def readout (l : G.Labelling I) (x : V) : ℕ × ℕ × (I → ℕ) :=
  (G.outside x, G.weight x, fun i => G.path x (l i).val)

def compact (l : G.Labelling I) : Multiset (ℕ × ℕ × (I → ℕ)) :=
  univ.val.map (G.readout l)

end Circuit
end WeightedOrchardMu

open WeightedOrchardMu

namespace WeightedOrchardMuChallenge

theorem terminal_reticulation_weight (g : Graph) (b q : ℕ)
    (hg : valid g) (hb : b ∈ g.taxa) (hq : parents g b = {q})
    (degree : 2 ≤ indegree g q) :
    R g q = 1 ∧ W g q = indegree g q - 1 := by
  sorry

theorem retained_endpoint_weight_loss (d A B : ℕ)
    (hd : 3 ≤ d) (hpaths : A ≤ B) :
    (d - 1) * B - (d - 2) * (B - A) = (d - 2) * A + B := by
  sorry

theorem compact_injective {V U I : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : Circuit V) (K : Circuit U) (l : G.Labelling I) (m : K.Labelling I)
    (o : G.Order G.tips) (h : G.compact l = K.compact m) :
    ∃ e : V ≃ U, (∀ i, e (l i).val = (m i).val) ∧
      (∀ x, G.outside x = K.outside (e x)) ∧
      (∀ x y, y ∈ G.child x ↔ e y ∈ K.child (e x)) ∧
      (∀ x y, G.path x y = K.path (e x) (e y)) := by
  sorry

end WeightedOrchardMuChallenge
