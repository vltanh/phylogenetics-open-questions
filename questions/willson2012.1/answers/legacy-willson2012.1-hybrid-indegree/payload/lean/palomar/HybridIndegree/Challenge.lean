module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace HybridIndegree

open Finset

abbrev Vertex (n : ℕ) := Fin (n + 1)

structure Network (n : ℕ) where
  parents : Vertex n → Finset (Vertex n)
  earlier : ∀ v p, p ∈ parents v → p < v
  rootParents : parents 0 = ∅
  nonempty : ∀ v, v ≠ 0 → (parents v).Nonempty

variable {n : ℕ} (N : Network n)

namespace Network

def Ancestor (a b : Vertex n) : Prop :=
  Relation.ReflTransGen (fun p v => p ∈ N.parents v) a b

def NormalPath (a b : Vertex n) : Prop :=
  Relation.ReflTransGen (fun p v => N.parents v = {p}) a b

def Normal (v : Vertex n) : Prop := (N.parents v).card = 1

def Hybrid (v : Vertex n) : Prop := 2 ≤ (N.parents v).card

end Network

/-- Normality is tree-child plus absence of shortcuts. Unobserved normal
vertices have at least two children, so edge subdivision is observable. -/
structure NormalNetwork (n : ℕ) extends Network n where
  observed : Finset (Vertex n)
  rootObserved : 0 ∈ observed
  treeChild : ∀ v, v ∉ observed → ∃ c, parents c = {v}
  notUnary : ∀ v, (parents v).card = 1 → v ∉ observed →
    ∃ a b, a ≠ b ∧ v ∈ parents a ∧ v ∈ parents b
  noShortcut : ∀ h p q, p ∈ parents h → q ∈ parents h → p ≠ q →
    ¬toNetwork.Ancestor p q

/-- Each nonroot vertex chooses exactly one parent. Choices are independent
in the displayed-tree interpretation. Normal vertices choose their sole parent. -/
structure ParentLaw (N : Network n) where
  probability : Vertex n → Vertex n → ℝ
  positive : ∀ v p, p ∈ N.parents v → 0 < probability v p
  normalized : ∀ v, v ≠ 0 → ∑ p ∈ N.parents v, probability v p = 1

/-- The finite recurrence for expected common-root-path length. It is the
rooted covariance kernel of independently chosen displayed trees. -/
structure Covariance (N : Network n) (A : ParentLaw N)
    (weight : Vertex n → ℝ) (K : Vertex n → Vertex n → ℝ) : Prop where
  symmetric : ∀ u v, K u v = K v u
  diagonal : ∀ v, K v v = weight v + ∑ p ∈ N.parents v, A.probability v p * K p p
  earlier : ∀ u v, u < v →
    K u v = ∑ p ∈ N.parents v, A.probability v p * K u p

structure AdmissibleWeight (N : Network n) (weight : Vertex n → ℝ) : Prop where
  nonnegative : ∀ v, 0 ≤ weight v
  root : weight 0 = 0
  hybrid : ∀ v, 2 ≤ (N.parents v).card → weight v = 0

def distance (K : Vertex n → Vertex n → ℝ) (u v : Vertex n) : ℝ :=
  K u u + K v v - 2 * K u v

abbrev KernelMatrix (n : ℕ) := Vertex n → Vertex n → ℝ

/-- Attach a new vertex to its selected parent in one displayed rooted tree.
The entries are common-root-path lengths, so old entries are unchanged. -/
def attach (w : Vertex n → ℝ) (v p : Vertex n) (M : KernelMatrix n) : KernelMatrix n :=
  fun i j => if i = v then
    (if j = v then M p p + w v else M p j)
  else if j = v then M i p else M i j

/-- Exact expectation over all independent parent choices through vertex k.
This nested finite sum applies to arbitrary functions of the displayed tree's
common-root-path matrix, not only to linear summaries. -/
noncomputable def treeExpectation (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) (f : KernelMatrix n → ℝ) : ℝ :=
  match k with
  | 0 => f (fun _ _ => 0)
  | k + 1 =>
    if hk : k + 1 ≤ n then
      let v : Vertex n := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      ∑ p ∈ N.parents v, A.probability v p *
        treeExpectation N A w k (fun M => f (attach w v p M))
    else treeExpectation N A w k f

/-- Average path distance in the explicitly enumerated independent-parent law. -/
noncomputable def treeAverageDistance (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (u v : Vertex n) : ℝ :=
  treeExpectation N A w n (fun M => distance M u v)

variable {ι : Type*} [Fintype ι]

/-- One hybrid with an arbitrary finite number of parents. Each parent has
one stem from the root and one pendant edge to an observed witness. -/
structure StarParameters (ι : Type*) where
  probability : ι → ℝ
  stem : ι → ℝ
  pendant : ι → ℝ
  tip : ℝ

structure StarData (ι : Type*) where
  rootWitness : ι → ℝ
  rootHybrid : ℝ
  witnessHybrid : ι → ℝ

namespace StarParameters

variable (P : StarParameters ι)

def observe : StarData ι where
  rootWitness i := P.stem i + P.pendant i
  rootHybrid := P.tip + ∑ i, P.probability i * P.stem i
  witnessHybrid i := P.stem i + P.pendant i +
    (P.tip + ∑ j, P.probability j * P.stem j) - 2 * P.probability i * P.stem i

def reweight (β : ι → ℝ) : StarParameters ι where
  probability := β
  stem i := P.probability i * P.stem i / β i
  pendant i := P.stem i + P.pendant i - P.probability i * P.stem i / β i
  tip := P.tip

structure Positive : Prop where
  probability : ∀ i, 0 < P.probability i
  normalized : ∑ i, P.probability i = 1
  stem : ∀ i, 0 < P.stem i
  pendant : ∀ i, 0 < P.pendant i
  tip : 0 < P.tip

end StarParameters

end HybridIndegree
-- END SHARED DEFINITIONS

namespace HybridIndegreeChallenge

open HybridIndegree Finset

theorem normal_network_tree_average_identifiable {n : ℕ}
    (G : NormalNetwork n) (A : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A w' x y) :
    w = w' := by
  sorry

theorem star_observations_iff {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) : P.observe = Q.observe ↔
    P.tip = Q.tip ∧
    (∀ i, P.stem i + P.pendant i = Q.stem i + Q.pendant i) ∧
    (∀ i, P.probability i * P.stem i = Q.probability i * Q.stem i) := by
  sorry

theorem star_fiber_reweight {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) (hQ : ∀ i, Q.probability i ≠ 0)
    (he : Q.observe = P.observe) : Q = P.reweight Q.probability := by
  sorry

theorem star_reweight_observations {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (β : ι → ℝ) (hβ : ∀ i, β i ≠ 0) :
    (P.reweight β).observe = P.observe := by
  sorry

theorem star_positive_reweight_iff {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (hP : P.Positive) (β : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i = 1) :
    (P.reweight β).Positive ↔
      ∀ i, P.probability i * P.stem i / (P.stem i + P.pendant i) < β i := by
  sorry

end HybridIndegreeChallenge
