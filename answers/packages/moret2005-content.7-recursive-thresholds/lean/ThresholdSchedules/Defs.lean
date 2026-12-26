import Mathlib

namespace ThresholdSchedules

variable {α : Type*} [DecidableEq α]

def Clique (d : α → α → ℝ) (q : ℝ) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d a b ≤ q

def MaxClique (d : α → α → ℝ) (q : ℝ) (S K : Finset α) : Prop :=
  K.Nonempty ∧ K ⊆ S ∧ Clique d q K ∧
  ∀ K' ⊆ S, K ⊆ K' → Clique d q K' → K' = K

def Diametral (d : α → α → ℝ) (S : Finset α) (a b : α) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, d x y ≤ d a b

/-- The midpoint identity on a geometric tree. -/
def MidpointLaw (α : Type*) [MetricSpace α] : Prop :=
  ∀ a b : α, ∃ m : α, ∀ x, max (dist a x) (dist b x) = dist m x + dist a b / 2

noncomputable def DiameterTrace [MetricSpace α] (S : Finset α) (a b : α) : Finset α := by
  classical
  exact S.filter fun x => max (dist a x) (dist b x) ≤ dist a b

inductive Reachable (d : α → α → ℝ) (V : Finset α) : Finset α → Prop
  | root : Reachable d V V
  | child {S K : Finset α} {q : ℝ} :
      Reachable d V S → MaxClique d q S K → Reachable d V K

noncomputable def StateSets [MetricSpace α] (U : Finset α) : Finset (Finset α) := by
  classical
  exact U.powerset.filter (Reachable dist U)

structure DiskRule (α : Type*) [DecidableEq α] where
  legal : Finset α → Finset (Finset α) → Prop
  proper : ∀ {S kids}, legal S kids → kids.Nonempty ∧ ∀ C ∈ kids, C ⊂ S

/-- A schedule of height at most h, with mandatory stops at the leaf cap. -/
inductive Schedule (R : DiskRule α) (cap : ℕ) : ℕ → Finset α → Prop
  | stop {h S} : S.card ≤ cap → Schedule R cap h S
  | split {h S kids} : cap < S.card → R.legal S kids →
      (∀ C ∈ kids, Schedule R cap h C) → Schedule R cap (h + 1) S

/-- Unrooted weighted binary phylogeny, with labels at exactly its leaves. -/
structure Phylogeny (Taxon V : Type*) where
  graph : SimpleGraph V
  tree : graph.IsTree
  label : Taxon ↪ V
  leaf_degree : ∀ a, (graph.neighborSet (label a)).ncard = 1
  internal_degree : ∀ x ∉ Set.range label, (graph.neighborSet x).ncard = 3
  length : V → V → ℝ
  positive : ∀ a b, graph.Adj a b → 0 < length a b
  symmetric : ∀ a b, length a b = length b a

namespace Phylogeny

variable {Taxon V : Type*}

noncomputable def path (T : Phylogeny Taxon V) (a b : V) : T.graph.Walk a b :=
  Classical.choose (((SimpleGraph.isTree_iff_existsUnique_path.mp T.tree).2 a b).exists)

def walkLength (w : V → V → ℝ) {G : SimpleGraph V} {a b : V} :
    G.Walk a b → ℝ
  | .nil => 0
  | .cons (u := u) (v := v) _ p => w u v + walkLength w p

noncomputable def vertexDistance (T : Phylogeny Taxon V) (a b : V) : ℝ :=
  walkLength T.length (T.path a b)

noncomputable def leafDistance (T : Phylogeny Taxon V) (a b : Taxon) : ℝ :=
  T.vertexDistance (T.label a) (T.label b)

def Displays (T : Phylogeny Taxon V) (a b c e : Taxon) : Prop :=
  Disjoint {v | v ∈ (T.path (T.label a) (T.label b)).support}
    {v | v ∈ (T.path (T.label c) (T.label e)).support}

def Agrees [DecidableEq Taxon] (T F : Phylogeny Taxon V) (K : Finset Taxon) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ e ∈ K, [a,b,c,e].Nodup →
    (T.Displays a b c e ↔ F.Displays a b c e)

def InWing (T : Phylogeny Taxon V) (endpoint neighbor : V) (x : Taxon) : Prop :=
  neighbor ∈ (T.path endpoint (T.label x)).support

def Nearest [LinearOrder Taxon] (T : Phylogeny Taxon V)
    (endpoint neighbor : V) (x : Taxon) : Prop :=
  T.InWing endpoint neighbor x ∧
  ∀ y, T.InWing endpoint neighbor y →
    T.vertexDistance endpoint (T.label x) < T.vertexDistance endpoint (T.label y) ∨
    (T.vertexDistance endpoint (T.label x) = T.vertexDistance endpoint (T.label y) ∧ x ≤ y)

def Representative [LinearOrder Taxon] (T : Phylogeny Taxon V) (K : Finset Taxon) : Prop :=
  ∃ (u v u₀ u₁ v₀ v₁ : V) (a b c e : Taxon),
    T.graph.Adj u v ∧ T.graph.Adj u u₀ ∧ T.graph.Adj u u₁ ∧
    T.graph.Adj v v₀ ∧ T.graph.Adj v v₁ ∧
    [v,u₀,u₁].Nodup ∧ [u,v₀,v₁].Nodup ∧
    T.Nearest u u₀ a ∧ T.Nearest u u₁ b ∧ T.Nearest v v₀ c ∧ T.Nearest v v₁ e ∧
    K = {a,b,c,e}

end Phylogeny

/-- Distances between nine groups. Each group is a clique with identical
    external neighborhoods at the levels in the example. -/
def groupDistance (a b : Fin 9) : ℝ :=
  |(![4,4,6,48,57,133,134,188,188] : Fin 9 → ℝ) a -
    (![4,4,6,48,57,133,134,188,188] : Fin 9 → ℝ) b|

def groupSize (a : Fin 9) : ℕ := if a.val < 4 then 3 else 1

def Component (d : α → α → ℝ) (q : ℝ) (S A : Finset α) : Prop :=
  ∃ a ∈ S, ∀ b, b ∈ A ↔ b ∈ S ∧
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ d x y ≤ q) a b

def ValidSeparator (q : ℝ) (X : Finset (Fin 9)) : Prop :=
  MaxClique groupDistance q Finset.univ X ∧
    ∃ A₁ A₂ : Finset (Fin 9), A₁ ≠ A₂ ∧
      Component groupDistance q (Finset.univ \ X) A₁ ∧
      Component groupDistance q (Finset.univ \ X) A₂

def LargestAtMost (q : ℝ) (X : Finset (Fin 9)) (k : ℕ) : Prop :=
  ∀ A, Component groupDistance q (Finset.univ \ X) A →
    (∑ a ∈ X ∪ A, groupSize a) ≤ k

def HasSeparatorAtMost (q : ℝ) (k : ℕ) : Prop :=
  ∃ X, ValidSeparator q X ∧ LargestAtMost q X k

def ReverseSigns (L : List ℤ) : List ℤ := L.reverse.map Neg.neg

def Rotate (L : List ℤ) (i : ℕ) : List ℤ := L.drop i ++ L.take i

def SameCircle (L K : List ℤ) : Prop :=
  ∃ i ≤ L.length, K = Rotate L i ∨ K = Rotate (ReverseSigns L) i

def ReverseInterval (L : List ℤ) (i j : ℕ) : List ℤ :=
  L.take i ++ ReverseSigns ((L.drop i).take (j - i)) ++ L.drop j

def Inversion (L K : List ℤ) : Prop :=
  ∃ A B : List ℤ, SameCircle L A ∧ SameCircle K B ∧
    ∃ i j : ℕ, i < j ∧ j ≤ A.length ∧ B = ReverseInterval A i j

inductive ExactSteps : ℕ → List ℤ → List ℤ → Prop
  | zero {L K} : SameCircle L K → ExactSteps 0 L K
  | next {k L A K} : Inversion L A → ExactSteps k A K → ExactSteps (k + 1) L K

def UsesMarkers (m : ℕ) (L : List ℤ) : Prop :=
  (L.map Int.natAbs).Nodup ∧ (L.map Int.natAbs).toFinset = (Finset.range m).image (· + 1)

end ThresholdSchedules
