module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped Classical

namespace TripartitionFibresChallenge

structure Network (n : ℕ) where
  Vertex : Type
  verticesFinite : Fintype Vertex
  arc : Vertex → Vertex → Bool
  root : Vertex
  leaf : Fin n → Vertex

def Network.path {n : ℕ} (G : Network n) (u v : G.Vertex) (p : List G.Vertex) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧
    ∀ e ∈ p.zip (p.drop 1), G.arc e.1 e.2 = true

def Network.reaches {n : ℕ} (G : Network n) (u v : G.Vertex) : Prop :=
  ∃ p, G.path u v p

def Network.Valid {n : ℕ} (G : Network n) : Prop :=
  (∀ v, G.reaches G.root v) ∧ ∀ v p, G.path v v p → p.length = 1

def Network.dominates {n : ℕ} (G : Network n) (u v : G.Vertex) : Prop :=
  ∀ p, G.path G.root v p → u ∈ p

def Network.inDegree {n : ℕ} (G : Network n) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.verticesFinite).filter (fun u => G.arc u v = true)).card

def Network.outDegree {n : ℕ} (G : Network n) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.verticesFinite).filter (fun u => G.arc v u = true)).card

def Network.treeChildBinary {n : ℕ} (G : Network n) : Prop :=
  (∀ v, G.reaches G.root v) ∧
    (∀ v p, G.path v v p → p.length = 1) ∧
    G.inDegree G.root = 0 ∧ G.outDegree G.root = 2 ∧
    Function.Injective G.leaf ∧
    (∀ v, G.outDegree v = 0 ↔ ∃ i, G.leaf i = v) ∧
    (∀ i, G.inDegree (G.leaf i) = 1) ∧
    (∀ v, v ≠ G.root → 0 < G.outDegree v →
      (G.inDegree v = 1 ∧ G.outDegree v = 2) ∨
      (G.inDegree v = 2 ∧ G.outDegree v = 1)) ∧
    ∀ v, 0 < G.outDegree v → ∃ w, G.arc v w = true ∧ G.inDegree w = 1

/-- The source tree-child class with outdegree two at tree vertices
and no upper bound on the indegree of hybrid vertices. -/
def Network.treeChildArbitraryIndegree {n : ℕ} (G : Network n) : Prop :=
  (∀ v, G.reaches G.root v) ∧
    (∀ v p, G.path v v p → p.length = 1) ∧
    G.inDegree G.root = 0 ∧ G.outDegree G.root = 2 ∧
    Function.Injective G.leaf ∧
    (∀ v, G.outDegree v = 0 ↔ ∃ i, G.leaf i = v) ∧
    (∀ i, G.inDegree (G.leaf i) = 1) ∧
    (∀ v, v ≠ G.root → 0 < G.outDegree v →
      (G.inDegree v = 1 ∧ G.outDegree v = 2) ∨
      (2 ≤ G.inDegree v ∧ G.outDegree v = 1)) ∧
    ∀ v, 0 < G.outDegree v → ∃ w, G.arc v w = true ∧ G.inDegree w = 1

abbrev Profile (n : ℕ) := Finset (Fin n) × Finset (Fin n)

noncomputable def Network.profile {n : ℕ} (G : Network n) (v : G.Vertex) : Profile n :=
  (Finset.univ.filter (fun i => G.reaches v (G.leaf i)),
   Finset.univ.filter (fun i => G.dominates v (G.leaf i)))

noncomputable def Network.multiplicity {n : ℕ} (G : Network n) (a : Profile n) : ℕ :=
  (@Finset.univ G.Vertex G.verticesFinite).sum fun v =>
    if G.profile v = a then G.inDegree v else 0

def Network.support {n : ℕ} (G : Network n) : Set (Profile n) :=
  {a | 0 < G.multiplicity a}

def ArcIso {n : ℕ} (G H : Network n) : Prop :=
  ∃ f : G.Vertex ≃ H.Vertex, f G.root = H.root ∧
    (∀ i, f (G.leaf i) = H.leaf i) ∧
    ∀ u v, G.arc u v = H.arc (f u) (f v)

def ReachIso {n : ℕ} (G H : Network n) : Prop :=
  ∃ f : G.Vertex ≃ H.Vertex, f G.root = H.root ∧
    (∀ i, f (G.leaf i) = H.leaf i) ∧
    ∀ u v, G.reaches u v ↔ H.reaches (f u) (f v)

/-- The leaf-labelled Hasse graph has fixed vertices (r,p,g,a,c) and
four indexed roles (x,u,h,d). Indices start at zero. -/
abbrev FamilyVertex (k : ℕ) := Fin 5 ⊕ (Fin k × Fin 4)

def reductionArc {k : ℕ} : FamilyVertex k → FamilyVertex k → Bool
  | .inl s, .inl t => decide (s.val = 1 ∧ (t.val = 2 ∨ t.val = 3))
  | .inl s, .inr (j, target) =>
      decide ((s.val = 0 ∧ j.val = 0 ∧ target.val = 0) ∨
        (s.val = 2 ∧ j.val = 0 ∧ target.val = 1))
  | .inr (i, kind), .inl t =>
      decide (i.val + 1 = k ∧
        ((kind.val = 0 ∧ t.val = 1) ∨ (kind.val = 1 ∧ t.val = 4)))
  | .inr (i, kind), .inr (j, target) =>
      decide
        ((j.val = i.val + 1 ∧ kind.val = target.val ∧ kind.val ≤ 1) ∨
         (i = j ∧ (kind.val = 1 ∧ target.val = 2 ∨ kind.val = 2 ∧ target.val = 3)))

def namedLeaf {k : ℕ} (i : Fin (k + 2)) : FamilyVertex k :=
  if h₀ : i.val = 0 then .inl 3
  else if h₁ : i.val = 1 then .inl 4
  else .inr (⟨i.val - 2, by omega⟩, 3)

def reduction (k : ℕ) : Network (k + 2) where
  Vertex := FamilyVertex k
  verticesFinite := inferInstance
  arc := reductionArc
  root := .inl 0
  leaf := namedLeaf

def receiver {k : ℕ} : Option (Fin k) → FamilyVertex k
  | none => .inl 2
  | some i => .inr (i, 2)

def completionArc {k : ℕ} (permutation : Equiv.Perm (Option (Fin k)))
    (u v : FamilyVertex k) : Bool :=
  reductionArc u v ||
    match u with
    | .inl kind => decide (kind.val = 0 ∧ v = receiver (permutation none))
    | .inr (i, kind) => decide (kind.val = 0 ∧ v = receiver (permutation (some i)))

def completion {k : ℕ} (permutation : Equiv.Perm (Option (Fin k))) : Network (k + 2) where
  Vertex := FamilyVertex k
  verticesFinite := inferInstance
  arc := completionArc permutation
  root := .inl 0
  leaf := namedLeaf

end TripartitionFibresChallenge
