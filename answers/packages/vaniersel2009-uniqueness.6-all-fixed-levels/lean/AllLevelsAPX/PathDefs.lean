module

public import AllLevelsAPX.Defs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

abbrev Arcs := Finset (ℕ × ℕ)

def Switching (N : Network) (S : Arcs) :=
  S ⊆ N.arcs.toFinset ∧
    ∀ v ∈ N.V, v ≠ N.root → (S.filter fun e => e.2 = v).card = 1

def reaches (S : Arcs) := Relation.ReflTransGen (fun a b => (a,b) ∈ S)

/-- A pendant region is closed under descendants and has a single entrance tail. -/
structure Region (N : Network) (p a x : ℕ) where
  vertices : Finset ℕ
  live : vertices ⊆ N.V
  tail : p ∈ N.V
  outside : p ∉ vertices
  root : N.root ∉ vertices
  inside : N.leaf a ∈ vertices
  away : N.leaf x ∉ vertices
  closed : ∀ u v, N.toGraph.rel u v → u ∈ vertices → v ∈ vertices
  enters : ∀ u v, N.toGraph.rel u v → u ∉ vertices → v ∈ vertices → u = p

def Dominates (g : Graph) (p a : ℕ) :=
  ∀ u v, g.rel u v → g.anc v a → ¬g.anc p u → g.anc v p

/-- A child subtree reaches both the taxon and the descendant of an incomparable vertex. -/
def mark (N : Network) (p a : ℕ) := ∃ q r t,
  N.toGraph.rel p q ∧ N.toGraph.anc q (N.leaf a) ∧ N.toGraph.anc q t ∧
  N.toGraph.anc r t ∧ ¬N.toGraph.anc p r ∧ ¬N.toGraph.anc r p

def height (g : Graph) (a : ℕ) := (g.V.filter fun x => g.anc x a).card

def Precedes (N : Network) (a b : ℕ) := ∃ p ∈ N.V,
  ¬ mark N p a ∧ mark N p b ∧
  ∀ q ∈ N.V, height N.toGraph q ≤ height N.toGraph p → mark N q a → mark N q b

def orderOf (N : Network) (n : ℕ) (label : ℕ → ℕ) (i : ℕ) :=
  ((range n).filter (fun j => Precedes N (label j) (label i))).card * (n+1) + i

def follows (N : Network) (x p q : ℕ) : Prop :=
  N.toGraph.rel p q ∧ N.toGraph.anc q (N.leaf x) ∧
  ∀ j, N.toGraph.rel p j → N.toGraph.anc j (N.leaf x) → j = q

def stepTo (N : Network) (x p q : ℕ) : Prop :=
  follows N x p q ∧ N.toGraph.indeg q = 1

def Arm (N : Network) (x : ℕ) := Relation.ReflTransGen (stepTo N x)

structure Fork (N : Network) (x h a : ℕ) where
  p : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  sink : ℕ
  exit : Region N p a x
  mate : Region N r h x
  first : Arm N x p u
  second : Arm N x r v
  attach : follows N x u sink
  other : follows N x v sink
  distinct : u ≠ v
  reticulation : N.toGraph.indeg sink = 2

end AllLevelsAPX
