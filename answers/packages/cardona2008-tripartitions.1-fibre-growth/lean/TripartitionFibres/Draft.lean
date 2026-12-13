module

public import Mathlib

public section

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

/-- All permutations give different, valid binary tree-child completions. -/
theorem completions_distinct {k : ℕ} (hk : 0 < k) :
    (∀ p : Equiv.Perm (Option (Fin k)),
      (completion p).treeChildBinary ∧ ReachIso (completion p) (reduction k)) ∧
    (∀ p q : Equiv.Perm (Option (Fin k)), ArcIso (completion p) (completion q) ↔ p = q) := by
  -- Every added edge is a shortcut. The unique backward chain of a
  -- identifies the senders. The labelled target leaves identify the receivers.
  sorry

/-- Theorem 2, every binary tree-child completion is obtained this way. -/
theorem all_completions {k : ℕ} (hk : 0 < k) (G : Network (k + 2))
    (hG : G.treeChildBinary) :
    ReachIso G (reduction k) ↔
      ∃! p : Equiv.Perm (Option (Fin k)), ArcIso G (completion p) := by
  -- The Hasse arcs are fixed. The k terminal subdividing vertices receive
  -- arcs. The predecessor of any other receiving donor would lose its tree child.
  sorry

/-- Theorem 2, exactly the permutations fixing the merge receiver preserve
the chosen tripartition set and multiset. -/
theorem completion_fibre {k : ℕ} (hk : 0 < k)
    (p : Equiv.Perm (Option (Fin k))) :
    ((completion p).support =
        (completion (Equiv.refl (Option (Fin k)))).support ↔ p none = none) ∧
    ((completion p).multiplicity =
        (completion (Equiv.refl (Option (Fin k)))).multiplicity ↔ p none = none) := by
  -- Compare the strict supports of the two leaves a and c with the
  -- target leaves. A nonroot donor to g gains c in its strict support.
  sorry

/-- The factorial lower bound in Theorem 1. -/
theorem factorial_common_multiset (k : ℕ) (hk : 0 < k) :
    ∃ G : Fin k.factorial → Network (k + 2),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  -- Enumerate the permutations of the k remaining receivers with the root fixed.
  sorry

/-- The explicit upper bound in Theorem 1, stated for any family of
pairwise nonisomorphic networks with common tripartition support. -/
theorem common_support_upper_bound {n m : ℕ} (hn : 3 ≤ n)
    (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ 2 ^ (8 * n) * (4 * n) ^ (n - 1) := by
  -- Encode each network by the chain lengths of equal visible profiles,
  -- the shortcut heads and their tails. Hasse arcs are determined by the order.
  sorry

/-- Theorem 3, one support class contains infinitely many distinct graphs. -/
theorem infinite_common_support {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  -- As the number of donors grows, the new donor profiles are repetitions.
  -- The graph sizes strictly grow and distinguish the sequence.
  sorry

/-- Theorem 3, arbitrarily large classes with a single multiset on a fixed
set of at least four taxa. -/
theorem unbounded_multiset_fibres {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  -- Use an equally sized partition of a long initial donor chain between
  -- two hybrid heads, keeping the other assignments fixed.
  sorry

end TripartitionFibresChallenge
