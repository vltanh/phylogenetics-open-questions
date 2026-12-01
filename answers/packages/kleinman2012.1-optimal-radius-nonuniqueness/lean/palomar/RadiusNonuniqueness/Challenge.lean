-- BEGIN SHARED DEFINITIONS
import Mathlib

/-!
Actual six-taxon split systems and scores, not a table-only optimization problem.
The representation roots each split at taxon 5: the stored side is its bit mask
in {0,...,4}. Three distinct compatible nontrivial splits encode a binary tree.
The split-equivalence theorem supplies the usual graph interpretation.

Every ordered coordinate is counted twice; hence raw integer scores are divided
by 32, while each coefficient is 16 times its Pauplin coefficient.
-/

set_option autoImplicit false

open scoped BigOperators

namespace RadiusNonuniqueness

abbrev Taxon := Fin 6
abbrev Coord := Taxon × Taxon
abbrev TreeId := Fin 105
abbrev Topology := Finset ℕ
abbrev Coefficients := TreeId → Coord → ℤ

def bit (s : ℕ) (i : Taxon) : Bool := s.testBit i.val

def bitCount (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Taxon => bit s i).card

def normal (universeMask s : ℕ) : ℕ :=
  min (s &&& universeMask) (universeMask ^^^ (s &&& universeMask))

def compatible (s t : ℕ) : Prop :=
  s &&& t = 0 ∨ s &&& t = s ∨ s &&& t = t

def nontrivialSplits : Finset ℕ :=
  (Finset.range 32).filter fun s => 2 ≤ bitCount s ∧ bitCount s ≤ 4

def acceptedTrees : Finset Topology :=
  (nontrivialSplits.powersetCard 3).filter fun t =>
    ∀ s ∈ t, ∀ u ∈ t, s ≠ u → (s &&& u = 0 ∨ s &&& u = s ∨ s &&& u = u)

/-- An exhaustive list, independently compared with acceptedTrees. -/
def topology : TreeId → Topology :=
  ![{3, 7, 15},
    {3, 7, 23},
    {3, 7, 24},
    {3, 11, 15},
    {3, 11, 20},
    {3, 11, 27},
    {3, 12, 15},
    {3, 12, 19},
    {3, 12, 28},
    {3, 19, 23},
    {3, 19, 27},
    {3, 20, 23},
    {3, 20, 28},
    {3, 24, 27},
    {3, 24, 28},
    {5, 7, 15},
    {5, 7, 23},
    {5, 7, 24},
    {5, 10, 15},
    {5, 10, 21},
    {5, 10, 26},
    {5, 13, 15},
    {5, 13, 18},
    {5, 13, 29},
    {5, 18, 23},
    {5, 18, 26},
    {5, 21, 23},
    {5, 21, 29},
    {5, 24, 26},
    {5, 24, 29},
    {6, 7, 15},
    {6, 7, 23},
    {6, 7, 24},
    {6, 9, 15},
    {6, 9, 22},
    {6, 9, 25},
    {6, 14, 15},
    {6, 14, 17},
    {6, 14, 30},
    {6, 17, 23},
    {6, 17, 25},
    {6, 22, 23},
    {6, 22, 30},
    {6, 24, 25},
    {6, 24, 30},
    {9, 11, 15},
    {9, 11, 20},
    {9, 11, 27},
    {9, 13, 15},
    {9, 13, 18},
    {9, 13, 29},
    {9, 18, 22},
    {9, 18, 27},
    {9, 20, 22},
    {9, 20, 29},
    {9, 25, 27},
    {9, 25, 29},
    {10, 11, 15},
    {10, 11, 20},
    {10, 11, 27},
    {10, 14, 15},
    {10, 14, 17},
    {10, 14, 30},
    {10, 17, 21},
    {10, 17, 27},
    {10, 20, 21},
    {10, 20, 30},
    {10, 26, 27},
    {10, 26, 30},
    {12, 13, 15},
    {12, 13, 18},
    {12, 13, 29},
    {12, 14, 15},
    {12, 14, 17},
    {12, 14, 30},
    {12, 17, 19},
    {12, 17, 29},
    {12, 18, 19},
    {12, 18, 30},
    {12, 28, 29},
    {12, 28, 30},
    {17, 19, 23},
    {17, 19, 27},
    {17, 21, 23},
    {17, 21, 29},
    {17, 25, 27},
    {17, 25, 29},
    {18, 19, 23},
    {18, 19, 27},
    {18, 22, 23},
    {18, 22, 30},
    {18, 26, 27},
    {18, 26, 30},
    {20, 21, 23},
    {20, 21, 29},
    {20, 22, 23},
    {20, 22, 30},
    {20, 28, 29},
    {20, 28, 30},
    {24, 25, 27},
    {24, 25, 29},
    {24, 26, 27},
    {24, 26, 30},
    {24, 28, 29},
    {24, 28, 30}]

def trivialSplits : Finset ℕ := {1, 2, 4, 8, 16, 31}

def splits (t : Topology) : Finset ℕ := trivialSplits ∪ t

def separated (s : ℕ) (p : Coord) : Bool :=
  decide (bit s p.1 ≠ bit s p.2)

def cut (s : ℕ) (p : Coord) : ℤ := if separated s p then 1 else 0

def separationCount (t : Topology) (p : Coord) : ℕ :=
  (t.filter fun s => separated s p).card

def restricted (t : Topology) (x : Taxon) : Topology :=
  let universeMask := 63 - 2 ^ x.val
  (t.image fun s => normal universeMask s).filter fun s =>
    2 ≤ bitCount s ∧ 2 ≤ bitCount (universeMask ^^^ s)

def rawBME (t : Topology) (p : Coord) : ℤ :=
  if p.1 = p.2 then 0 else ↑(16 / 2 ^ (1 + separationCount t p) : ℕ)

def rawDeletion (t : Topology) (x : Taxon) (p : Coord) : ℤ :=
  if p.1 = x ∨ p.2 = x then 0 else rawBME (restricted t x) p

def rawMixture (t : Topology) (p : Coord) : ℤ :=
  rawBME t p + ∑ x : Taxon, rawDeletion t x p

def base : Coefficients := fun t => rawBME (topology t)
def mixture : Coefficients := fun t => rawMixture (topology t)

noncomputable def score (a : Coefficients) (t : TreeId) (d : Coord → ℝ) : ℝ :=
  (∑ p : Coord, (a t p : ℝ) * d p) / 32

def integerScore (a : Coefficients) (t : TreeId) (d : Coord → ℤ) : ℤ :=
  ∑ p : Coord, a t p * d p

def treeMetric (t : TreeId) (w : ℕ → ℝ) (p : Coord) : ℝ :=
  ∑ s ∈ splits (topology t), w s * (cut s p : ℝ)

/-- Strict uniform-error radius, for arbitrary positive edge weights.
Allowing nonsymmetric noisy arrays only strengthens the proved guarantee. -/
def HasRadius (a : Coefficients) (r : ℝ) : Prop :=
  ∀ (t : TreeId) (w : ℕ → ℝ) (m ε : ℝ) (d : Coord → ℝ),
    0 < m →
    (∀ s ∈ splits (topology t), m ≤ w s) →
    0 ≤ ε →
    ε < r * m →
    (∀ p, |d p - treeMetric t w p| ≤ ε) →
    ∀ u : TreeId, u ≠ t → score a t d < score a u d

def ExactHalfRadius (a : Coefficients) : Prop :=
  HasRadius a (1 / 2) ∧ ∀ r : ℝ, 1 / 2 < r → ¬HasRadius a r

def gap (a : Coefficients) (t u : TreeId) (s : ℕ) : ℤ :=
  ∑ p : Coord, (a u p - a t p) * cut s p

def normDifference (a : Coefficients) (t u : TreeId) : ℤ :=
  ∑ p : Coord, |a u p - a t p|

def signal (a : Coefficients) (t u : TreeId) : ℤ :=
  ∑ s ∈ splits (topology t), gap a t u s

def PairCertificate (a : Coefficients) (t u : TreeId) : Prop :=
  (∀ s ∈ splits (topology t), 0 ≤ gap a t u s) ∧
  0 < normDifference a t u ∧
  normDifference a t u ≤ 2 * signal a t u

def Certified (a : Coefficients) : Prop :=
  ∀ t u : TreeId, t ≠ u → PairCertificate a t u

/-- The function f in Kleinman's equation (3.9); the empty split has value 0. -/
def splitWeight (s : ℕ) : ℤ :=
  let z := normal 63 s
  if z = 0 then 0 else
    if bitCount z = 1 ∨ bitCount z = 5 then 6 else 7

/-- Taxa have the same off-path attachment exactly when their signatures
on the splits separating the two endpoints agree. -/
def attachmentClass (t : Topology) (p : Coord) (x : Taxon) : ℕ :=
  ∑ y : Taxon,
    if y ≠ p.1 ∧ y ≠ p.2 ∧
        (∀ s ∈ t, separated s p = true → bit s x = bit s y)
    then 2 ^ y.val else 0

def pathBlocks (t : Topology) (p : Coord) : Finset ℕ :=
  (Finset.univ.filter fun x : Taxon => x ≠ p.1 ∧ x ≠ p.2).image
    (attachmentClass t p)

/-- Literal subset-sum formula (3.9), with f(empty)=0. -/
def kleinmanCoefficient (t : Topology) (p : Coord) : ℚ :=
  if p.1 = p.2 then 0 else
    let blocks := pathBlocks t p
    (∑ selected ∈ blocks.powerset,
      ((splitWeight ((∑ b ∈ selected, b) ||| 2 ^ p.1.val) -
        splitWeight ((∑ b ∈ selected, b) ||| 2 ^ p.1.val ||| 2 ^ p.2.val) : ℤ) : ℚ))
      / (2 : ℚ) ^ blocks.card

def FConsistent : Prop :=
  ∀ (t : TreeId) (s : Fin 31),
    let z := s.val + 1
    let v := ∑ p : Coord, mixture t p * cut z p
    if z ∈ splits (topology t)
    then v = 32 * splitWeight z
    else 32 * splitWeight z < v

def relabelMask (π : Equiv.Perm Taxon) (s : ℕ) : ℕ :=
  ∑ i : Taxon, if bit s i then 2 ^ (π i).val else 0

def relabelTopology (π : Equiv.Perm Taxon) (t : Topology) : Topology :=
  t.image fun s => normal 63 (relabelMask π s)

def PermutationInvariant : Prop :=
  ∀ (π : Equiv.Perm Taxon) (t : TreeId) (p : Coord),
    rawMixture (relabelTopology π (topology t)) (π p.1, π p.2) = mixture t p

def witnessT : TreeId := 35
def witnessU : TreeId := 56

def witnessMatrix : Taxon → Taxon → ℤ :=
  ![![0, 3, 3, 2, 3, 4],
    ![3, 0, 2, 4, 4, 2],
    ![3, 2, 0, 3, 5, 3],
    ![2, 4, 3, 0, 4, 5],
    ![3, 4, 5, 4, 0, 3],
    ![4, 2, 3, 5, 3, 0]]

def witnessData (p : Coord) : ℤ := witnessMatrix p.1 p.2

def StrictMetric (d : Coord → ℤ) : Prop :=
  (∀ i : Taxon, d (i, i) = 0) ∧
  (∀ i j : Taxon, d (i, j) = d (j, i)) ∧
  (∀ i j : Taxon, i ≠ j → 0 < d (i, j)) ∧
  (∀ i j k : Taxon, i ≠ j → j ≠ k → i ≠ k →
    d (i, k) < d (i, j) + d (j, k))

def UniqueMinimum (a : Coefficients) (d : Coord → ℤ) (t : TreeId) : Prop :=
  ∀ u : TreeId, u ≠ t → integerScore a t d < integerScore a u d

def unitMetric (t : TreeId) (p : Coord) : ℤ :=
  ∑ s ∈ splits (topology t), cut s p

def boundaryTwice (p : Coord) : ℤ :=
  unitMetric witnessT p + unitMetric witnessU p

/-- A general finite observation family; positivity is encoded in ActiveSeparating. -/
def WeightedScore {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O) (cost : I → O → ℝ) (a : A) : ℝ :=
  ∑ i : I, weights i * cost i (observe i a)

def ActiveSeparating {I A O : Type*}
    (weights : I → ℝ) (observe : I → A → O) : Prop :=
  ∀ a b : A, a ≠ b → ∃ i, 0 < weights i ∧ observe i a ≠ observe i b

end RadiusNonuniqueness
-- END SHARED DEFINITIONS

namespace RadiusNonuniquenessChallenge
open RadiusNonuniqueness

theorem finite_cone_gap
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (a : P → ℝ) (b : S → P → ℝ)
    (w : S → ℝ) (d : P → ℝ) (m ε : ℝ)
    (hm : 0 < m) (heps : ε < m / 2)
    (hw : ∀ s ∈ edges, m ≤ w s)
    (herr : ∀ p, |d p - ∑ s ∈ edges, w s * b s p| ≤ ε)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p : P, a p * b s p)
    (hnorm : 0 < ∑ p : P, |a p|)
    (hcertificate : (∑ p : P, |a p|) ≤
      2 * ∑ s ∈ edges, ∑ p : P, a p * b s p) :
    0 < ∑ p : P, a p * d p := by
  sorry

theorem certified_has_half_radius (a : Coefficients) (hc : Certified a) :
    HasRadius a (1 / 2) := by
  sorry

theorem mixture_exact_half_radius : ExactHalfRadius mixture := by
  sorry

theorem bme_has_half_radius : HasRadius base (1 / 2) := by
  sorry

theorem witness_scores :
    score base witnessT (fun p => (witnessData p : ℝ)) = 141 / 16 ∧
    score mixture witnessU (fun p => (witnessData p : ℝ)) = 437 / 8 := by
  sorry

theorem symmetric_counterexample :
    (∀ (t : TreeId) (p : Coord),
      (mixture t p : ℚ) / 16 = kleinmanCoefficient (topology t) p) ∧
    FConsistent ∧ PermutationInvariant ∧ ExactHalfRadius mixture ∧
    StrictMetric witnessData ∧ UniqueMinimum base witnessData witnessT ∧
    UniqueMinimum mixture witnessData witnessU ∧ witnessT ≠ witnessU := by
  sorry

theorem separating_mixture_unique
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ActiveSeparating weights observe)
    (target : A) (cost : I → O → ℝ)
    (hweak : ∀ (i : I) (other : A),
      cost i (observe i target) ≤ cost i (observe i other))
    (hstrict : ∀ (i : I) (other : A), observe i target ≠ observe i other →
      cost i (observe i target) < cost i (observe i other)) :
    ∀ other : A, other ≠ target →
      WeightedScore weights observe cost target <
        WeightedScore weights observe cost other := by
  sorry

theorem nonseparating_identical_scores
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ¬ActiveSeparating weights observe) :
    ∃ a b : A, a ≠ b ∧
      ∀ cost : I → O → ℝ,
        WeightedScore weights observe cost a = WeightedScore weights observe cost b := by
  sorry

end RadiusNonuniquenessChallenge
