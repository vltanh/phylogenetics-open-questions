module
public import Mathlib

@[expose] public section
namespace SubnetworkDistance
open Finset
open scoped Classical
noncomputable section

/-- Vertex numbers name a presentation; isomorphism may permute them. -/
structure Graph where
  nodes : Finset ℕ
  edge : ℕ → ℕ → Bool
  label : ℕ → Option ℕ

def arc (G : Graph) (v w : ℕ) : Prop := G.edge v w = true

def parents (G : Graph) (w : ℕ) := G.nodes.filter (fun v => arc G v w)
def children (G : Graph) (v : ℕ) := G.nodes.filter (fun w => arc G v w)
def reachable (G : Graph) := Relation.ReflTransGen (arc G)

def Valid (G : Graph) : Prop :=
  (∀ u v, arc G u v → u ∈ G.nodes ∧ v ∈ G.nodes) ∧
  (∃ rank : ℕ → ℕ, ∀ u v, arc G u v → rank u < rank v) ∧
  (∀ v ∈ G.nodes, (G.label v).isSome = true ↔ children G v = ∅) ∧
  (∀ u ∈ G.nodes, ∀ v ∈ G.nodes, ∀ a, G.label u = some a → G.label v = some a → u = v)

def Rooted (G : Graph) : Prop :=
  ∃ r ∈ G.nodes, ∀ v ∈ G.nodes, reachable G r v

def ChildCondition (G : Graph) (t : ℕ) : Prop :=
  ∀ u ∈ G.nodes, (children G u).Nonempty → ∃ v ∈ children G u, (parents G v).card ≤ t

def cone (G : Graph) (u : ℕ) : Graph where
  nodes := G.nodes.filter (reachable G u)
  edge := fun x y => decide (reachable G u x ∧ reachable G u y ∧ arc G x y)
  label := G.label

/-- Names represent blocks of a partition by their equivalence relation. -/
def blockSize (G : Graph) (P : ℕ → ℕ → Prop) (u : ℕ) : ℕ :=
  (G.nodes.filter (P u)).card

def refine (G : Graph) (P : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  P x y ∧ ∀ z ∈ G.nodes,
    ((children G x).filter (P z)).card = ((children G y).filter (P z)).card ∧
    ((parents G x).filter (P z)).card = ((parents G y).filter (P z)).card

def splitRound (G : Graph) (t : ℕ) (P : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  let R := refine G P
  R x y ∧ (x = y ∨ t < blockSize G R x)

def partitionAt (G : Graph) (t : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0 => fun x y => G.label x = G.label y
  | k+1 => splitRound G t (partitionAt G t k)

def HasAddress (G : Graph) (v a : ℕ) : ℕ → Prop
  | 0 => G.label v = some a
  | n+1 => ∃ w ∈ children G v, (parents G w).card = 1 ∧ HasAddress G w a n

def key (G : Graph) (v : ℕ) : ℕ × ℕ :=
  let a := sInf {b : ℕ | ∃ n, HasAddress G v b n}
  (a, sInf {n : ℕ | HasAddress G v a n})

def keyCode (G : Graph) : Set (ℕ × ℕ) × Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (key G '' (↑G.nodes : Set ℕ), {p | ∃ x ∈ G.nodes, ∃ y ∈ children G x,
    p = (key G x, key G y)})

end
end SubnetworkDistance
