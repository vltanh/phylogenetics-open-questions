module

public import HybridIndegree.Challenge
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace HybridIndegree

open scoped Matrix

abbrev ParentIndex {n : ℕ} (N : Network n) (h : Vertex n) := ↥(N.parents h)

/-- Rooted covariance calculated entirely from the observed distances. -/
def observedCovariance {n : ℕ} (d : Vertex n → Vertex n → ℝ)
    (u v : Vertex n) : ℝ := (d 0 u + d 0 v - d u v) / 2

/-- A square system of observed cross-covariances. A none row is the
normalization equation; a some z row uses an observed vertex outside every
parent's descendant cone. The other witnesses are normal descendants. -/
structure ObservationSystem {n : ℕ} (G : NormalNetwork n) (h : Vertex n) where
  parentWitness : ParentIndex G.toNetwork h → Vertex n
  parentObserved : ∀ p, parentWitness p ∈ G.observed
  parentPath : ∀ p, G.toNetwork.NormalPath p.val (parentWitness p)
  descendant : Vertex n
  descendantObserved : descendant ∈ G.observed
  descendantPath : G.toNetwork.NormalPath h descendant
  row : ParentIndex G.toNetwork h → Option (Vertex n)
  rowObserved : ∀ i z, row i = some z → z ∈ G.observed
  external : ∀ i z, row i = some z →
    ∀ p ∈ G.parents h, ¬G.toNetwork.Ancestor p z

namespace ObservationSystem

variable {n : ℕ} {G : NormalNetwork n} {h : Vertex n}

def matrix (S : ObservationSystem G h) (d : Vertex n → Vertex n → ℝ) :
    Matrix (ParentIndex G.toNetwork h) (ParentIndex G.toNetwork h) ℝ :=
  Matrix.of fun i j => match S.row i with
    | none => 1
    | some z => observedCovariance d z (S.parentWitness j)

def target (S : ObservationSystem G h) (d : Vertex n → Vertex n → ℝ) :
    ParentIndex G.toNetwork h → ℝ :=
  fun i => match S.row i with
    | none => 1
    | some z => observedCovariance d z S.descendant

/-- Explicit data-based reconstruction by a finite matrix inverse. -/
def recover (S : ObservationSystem G h) (d : Vertex n → Vertex n → ℝ) :
    ParentIndex G.toNetwork h → ℝ := (S.matrix d)⁻¹ *ᵥ S.target d

end ObservationSystem

/-- Each parent has an exclusive ancestral normal fork and an observed side
leaf. The fork's incoming weight will be required to be strictly positive.
These are graph/path assumptions, with no rank or recovery assumption. -/
structure PrivateForkFamily {n : ℕ} (G : NormalNetwork n) (h : Vertex n) where
  fork : ParentIndex G.toNetwork h → Vertex n
  parentChild : ParentIndex G.toNetwork h → Vertex n
  sideChild : ParentIndex G.toNetwork h → Vertex n
  distinct : ∀ i, parentChild i ≠ sideChild i
  parentEdge : ∀ i, G.parents (parentChild i) = {fork i}
  sideEdge : ∀ i, G.parents (sideChild i) = {fork i}
  parentPath : ∀ i, G.toNetwork.NormalPath (parentChild i) i.val
  side : ParentIndex G.toNetwork h → Vertex n
  sideObserved : ∀ i, side i ∈ G.observed
  sidePath : ∀ i, G.toNetwork.NormalPath (sideChild i) (side i)
  exclusive : ∀ i j, i ≠ j → ¬G.toNetwork.Ancestor (fork i) j.val

end HybridIndegree
-- END SHARED DEFINITIONS

namespace HybridIndegreeChallenge

open HybridIndegree

theorem external_rows_recover_inheritance {n : ℕ} {G : NormalNetwork n} {h : Vertex n}
    (A : ParentLaw G.toNetwork) {w : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hh : 2 ≤ (G.parents h).card)
    (S : ObservationSystem G h)
    (hdet : (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0) :
    S.recover (treeAverageDistance G.toNetwork A w) = fun p => A.probability h p.val := by
  sorry

theorem unknown_inheritance_from_observed_rank {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (S : ∀ h, 2 ≤ (G.parents h).card → ObservationSystem G h)
    (hdet : ∀ h hh, ((S h hh).matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  sorry

theorem unknown_inheritance_from_private_forks {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (F : ∀ h, 2 ≤ (G.parents h).card → PrivateForkFamily G h)
    (hpos : ∀ h hh i, 0 < w ((F h hh).fork i))
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  sorry

end HybridIndegreeChallenge
