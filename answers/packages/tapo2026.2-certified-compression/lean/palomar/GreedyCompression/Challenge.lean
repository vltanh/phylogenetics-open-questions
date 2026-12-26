module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace GreedyCompression

open scoped BigOperators

abbrev Edge := Nat × Nat
abbrev Dissimilarity := Nat → Nat → ℝ

structure Tree where
  vertices : Finset Nat
  edges : Finset Edge
  leaves : Finset Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

def Neighbor (T : Tree) (u v : Nat) : Prop := edge u v ∈ T.edges

def IsPath (T : Tree) (u v : Nat) (p : List Nat) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧
    ∀ e ∈ p.zip (p.drop 1), Neighbor T e.1 e.2

def Binary (T : Tree) : Prop :=
  T.leaves ⊆ T.vertices ∧ 3 ≤ T.leaves.card ∧
  (∀ e ∈ T.edges, e.1 < e.2 ∧ e.1 ∈ T.vertices ∧ e.2 ∈ T.vertices) ∧
  (∀ u ∈ T.vertices, ∀ v ∈ T.vertices, ∃! p, IsPath T u v p) ∧
  ∀ u ∈ T.vertices,
    (T.vertices.filter fun v => edge u v ∈ T.edges).card = if u ∈ T.leaves then 1 else 3

noncomputable def pathLength (T : Tree) (u v : Nat) : Nat :=
  sInf {n | ∃ p, IsPath T u v p ∧ p.length = n + 1}

def ReachesWithout (T : Tree) (e : Edge) :=
  Relation.ReflTransGen (fun u v => Neighbor T u v ∧ edge u v ≠ e)

noncomputable def sideWeight (T : Tree) (e : Edge) (u i : Nat) : ℝ := by
  classical
  exact if ReachesWithout T e u i then ((2 : ℝ) ^ pathLength T u i)⁻¹ else 0

noncomputable def CrossProb (T : Tree) (e : Edge) (i j : Nat) : ℝ :=
  sideWeight T e e.1 i * sideWeight T e e.2 j +
  sideWeight T e e.2 i * sideWeight T e e.1 j

def leafPairs (T : Tree) : Finset Edge :=
  (T.leaves.product T.leaves).filter fun p => p.1 < p.2

noncomputable def Separation (T : Tree) (e f : Edge) : Nat :=
  if e = f then 0 else
    1 + min (min (pathLength T e.1 f.1) (pathLength T e.1 f.2))
      (min (pathLength T e.2 f.1) (pathLength T e.2 f.2))

noncomputable def CrossMean (T : Tree) (e : Edge) (D : Dissimilarity) : ℝ :=
  ∑ p ∈ leafPairs T, CrossProb T e p.1 p.2 * D p.1 p.2

noncomputable def AddScore (T : Tree) (e : Edge) (D old : Dissimilarity) (x : Nat) : ℝ :=
  ((∑ i ∈ T.leaves, (sideWeight T e e.1 i + sideWeight T e e.2 i) * D x i) -
    CrossMean T e old) / 2

noncomputable def Pauplin (T : Tree) (D : Dissimilarity) : ℝ :=
  ∑ p ∈ leafPairs T, 2 / (2 : ℝ)^(pathLength T p.1 p.2) * D p.1 p.2

def Insert (T : Tree) (e : Edge) (x v : Nat) : Tree :=
  ⟨insert x (insert v T.vertices),
   insert (edge v x) (insert (edge v e.1) (insert (edge v e.2) (T.edges.erase e))),
   insert x T.leaves⟩

noncomputable def Bound (T : Tree) (e f : Edge) (lo hi : ℝ) : ℝ :=
  (hi - lo) * (1 - 1 / (2 : ℝ)^(Separation T e f)) / 2

def ResidualIn (T : Tree) (D approx : Dissimilarity) (lo hi : ℝ) : Prop :=
  ∀ p ∈ leafPairs T, lo ≤ D p.1 p.2 - approx p.1 p.2 ∧
    D p.1 p.2 - approx p.1 p.2 ≤ hi

structure SymmetricFactor (r : Nat) where
  offsets : Nat → ℝ
  values : Nat → Fin r → ℝ
  coefficients : Fin r → ℝ

noncomputable def Model {r : Nat} (F : SymmetricFactor r) : Dissimilarity :=
  fun i j => F.offsets i + F.offsets j +
    ∑ a, F.coefficients a * F.values i a * F.values j a

noncomputable def Average (T : Tree) (e : Edge) (u : Nat) (f : Nat → ℝ) : ℝ :=
  ∑ i ∈ T.leaves, sideWeight T e u i * f i

end GreedyCompression

namespace GreedyCompressionChallenge

open GreedyCompression

open scoped BigOperators

theorem pauplin_insertion_score (T : Tree) (hT : Binary T)
    (e : Edge) (he : e ∈ T.edges) (x v : Nat) (hx : x ∉ T.vertices)
    (hv : v ∉ T.vertices) (hDistinct : x ≠ v) (D : Dissimilarity)
    (hD : ∀ i j, D i j = D j i) :
    Pauplin (Insert T e x v) D - Pauplin T D = AddScore T e D D x := by
  sorry

theorem cross_law_total_variation (T : Tree) (hT : Binary T)
    (e f : Edge) (he : e ∈ T.edges) (hf : f ∈ T.edges) :
    (∑ p ∈ leafPairs T, |CrossProb T e p.1 p.2 - CrossProb T f p.1 p.2|) / 2 =
      1 - 1 / (2 : ℝ)^(Separation T e f) := by
  sorry

theorem factor_cross_mean (T : Tree) (hT : Binary T) (e : Edge) (he : e ∈ T.edges)
    (r : Nat) (F : SymmetricFactor r) :
    CrossMean T e (Model F) =
      Average T e e.1 F.offsets + Average T e e.2 F.offsets +
      ∑ a, F.coefficients a * Average T e e.1 (fun i => F.values i a) *
        Average T e e.2 (fun i => F.values i a) := by
  sorry

theorem compressed_margin_bound (T : Tree) (hT : Binary T)
    (e f : Edge) (he : e ∈ T.edges) (hf : f ∈ T.edges)
    (D approx : Dissimilarity) (lo hi : ℝ) (hResidual : ResidualIn T D approx lo hi)
    (x : Nat) :
    |(AddScore T e D approx x - AddScore T f D approx x) -
      (AddScore T e D D x - AddScore T f D D x)| ≤ Bound T e f lo hi := by
  sorry

theorem compressed_winner_certified (T : Tree) (hT : Binary T)
    (e : Edge) (he : e ∈ T.edges) (D approx : Dissimilarity) (lo hi : ℝ)
    (hResidual : ResidualIn T D approx lo hi) (x : Nat)
    (hGap : ∀ f ∈ T.edges, f ≠ e →
      Bound T e f lo hi < AddScore T f D approx x - AddScore T e D approx x) :
    ∀ f ∈ T.edges, f ≠ e → AddScore T e D D x < AddScore T f D D x := by
  sorry

theorem omitted_contrast_reverses_near_tie (eta s : ℝ)
    (hs : 0 < s) (hEta : s < eta / 2) :
    -s / 2 < 0 ∧ 0 < -s / 2 + eta / 4 := by
  sorry

end GreedyCompressionChallenge
