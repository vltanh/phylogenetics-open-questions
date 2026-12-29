module

public import OneComponentNormal.Defs
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public noncomputable section

namespace OneComponentNormal

/-!
# The adjacency data of a one-component tree-child network

The stem points to `root`. Reticulation `x ∈ D` points to a separate leaf labelled
`x`. The remaining vertices have arbitrary names in `V` and form `verts`.
For each of them, `kids` lists its children in `verts`, `hyb` its reticulation
children, and `tips` its own taxon label if it is a leaf. Lists of arcs are
multisets so that the order of the outgoing edges has no significance.
-/

/-- A binary stem-rooted graph with one leaf below each reticulation. -/
structure Network (X : Finset ℕ) (k : ℕ) where
  V : Type
  verts : Multiset V
  distinct : verts.Nodup
  root : V
  D : Finset ℕ
  subset : D ⊆ X
  card : D.card = k
  kids : V → Multiset V
  hyb : V → Multiset ℕ
  tips : V → Multiset ℕ
  incoming : {root} + verts.bind kids = verts
  retics : verts.bind hyb = D.val + D.val
  labels : verts.bind tips = (X \ D).val
  rank : V → ℕ
  acyclic : ∀ v ∈ verts, ∀ w ∈ kids v, rank w < rank v
  degree : ∀ v ∈ verts,
    (∃ x, tips v = {x} ∧ hyb v = 0 ∧ kids v = 0) ∨
    (∃ x w, tips v = 0 ∧ hyb v = {x} ∧ kids v = {w}) ∨
    (∃ a b, tips v = 0 ∧ hyb v = 0 ∧ kids v = {a} + {b})

namespace Network

variable {X : Finset ℕ} {k : ℕ}

def Edge (G : Network X k) (v w : G.V) : Prop := w ∈ G.kids v

/-- A reticulation has no path between its parents. A path ending at a parent
cannot contain a reticulation since all reticulations have leaf children. -/
def Normal (G : Network X k) : Prop :=
  ∀ v ∈ G.verts, ∀ x ∈ G.hyb v, ∀ w, Relation.TransGen G.Edge v w → x ∉ G.hyb w

/-- A rooted incidence-preserving map whose restriction to active vertices
is bijective, expressed by multiset equality between repetition-free lists. -/
def Iso (G H : Network X k) : Prop :=
  ∃ f : G.V → H.V, f G.root = H.root ∧ G.verts.map f = H.verts ∧
    ∀ v ∈ G.verts, H.kids (f v) = (G.kids v).map f ∧
      H.hyb (f v) = G.hyb v ∧ H.tips (f v) = G.tips v

/-- Count rooted taxon-preserving isomorphism classes of normal networks. -/
def graphCount (X : Finset ℕ) (k : ℕ) : ℕ :=
  Nat.card (Quot (fun G H : {N : Network X k // N.Normal} => G.val.Iso H.val))

end Network

namespace Core

/-- Subtrees with multiplicity, one per vertex of the term. -/
def nodes : Core → Multiset Core
  | leaf a => {leaf a}
  | mark x t => {mark x t} + t.nodes
  | fork a b => {fork a b} + (a.nodes + b.nodes)

def children : Core → Multiset Core
  | leaf _ => 0
  | mark _ t => {t}
  | fork a b => {a} + {b}

def hybrids : Core → Multiset ℕ
  | mark x _ => {x}
  | _ => 0

def taxa : Core → Multiset ℕ
  | leaf x => {x}
  | _ => 0

end Core

/-- Reading a core below each vertex respects every arc and label. -/
def Network.Read {X : Finset ℕ} {k : ℕ} (G : Network X k) (f : G.V → Core) : Prop :=
  ∀ v ∈ G.verts, (f v).children = (G.kids v).map f ∧
    (f v).hybrids = G.hyb v ∧ (f v).taxa = G.tips v

end OneComponentNormal
