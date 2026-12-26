import Mathlib

/-! Literal six-taxon split trees and Kingman merger histories.
All masks refer to subsets of {0,...,5}; the fixed doubleton blocks are {2,3}, {4,5}.
No species-tree or scoring coefficient is assumed by these definitions. -/

namespace SizeContraction

abbrev SplitTree := Finset ℕ

def taxa (m : ℕ) : Finset ℕ := (Finset.range 6).filter fun i => m.testBit i

def quartetMasks : Finset ℕ := (Finset.range 64).filter fun q => (taxa q).card = 4

def agrees (q s t : ℕ) : Prop :=
  ((taxa s) ∩ taxa q).card = 2 ∧
    ((taxa s) ∩ taxa q = (taxa t) ∩ taxa q ∨
     (taxa s) ∩ taxa q = taxa q \ taxa t)

instance (q s t : ℕ) : Decidable (agrees q s t) := by unfold agrees; infer_instance

def score (candidate source : SplitTree) : ℕ :=
  (quartetMasks.filter fun q => ∃ s ∈ candidate, ∃ t ∈ source, agrees q s t).card

def baseEdges : SplitTree := {12, 15}

def central (g : Fin 3) : ℕ := if g = 0 then 3 else if g = 1 then 13 else 14

def gene (g : Fin 3) : SplitTree := insert (central g) baseEdges

def retained (g : Fin 3) (mask : Fin 8) : SplitTree :=
  (if mask.val.testBit 0 then {12} else ∅) ∪
  (if mask.val.testBit 1 then {15} else ∅) ∪
  (if mask.val.testBit 2 then {central g} else ∅)

def gap (g : Fin 3) (mask : Fin 8) : ℤ :=
  (score (gene 1) (retained g mask) : ℤ) - score (gene 0) (retained g mask)

def centralMass (w : Fin 8 → ℝ) : ℝ := w 4 + w 5 + w 6 + w 7

def expectedGap (w : Fin 8 → ℝ) (g : Fin 3) : ℝ :=
  ∑ k : Fin 8, w k * (gap g k : ℝ)

inductive GeneTree where
  | leaf : Fin 6 → GeneTree
  | node : GeneTree → GeneTree → GeneTree
  deriving DecidableEq, Repr

def leafMask : GeneTree → ℕ
  | .leaf i => 2 ^ i.val
  | .node a b => leafMask a + leafMask b

def cladeMasks : GeneTree → List ℕ
  | .leaf _ => []
  | .node a b => (leafMask a + leafMask b) :: (cladeMasks a ++ cladeMasks b)

def unrootedSplits (t : GeneTree) : SplitTree :=
  (((cladeMasks t).toFinset).filter fun m => 2 ≤ (taxa m).card ∧ (taxa m).card ≤ 4).image
    fun m => min m (63 - m)

def pickOne {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: xs => (a, xs) :: (pickOne xs).map (fun p => (p.1, a :: p.2))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: xs => (pickOne xs).map (fun p => (a, p.1, p.2)) ++
      (pairs xs).map (fun p => (p.1, p.2.1, a :: p.2.2))

def mergeSteps (xs : List GeneTree) : List (List GeneTree) :=
  (pairs xs).map fun p => GeneTree.node p.1 p.2.1 :: p.2.2

/-- Three mergers suffice at the root of the protected four-lineage experiment.
Every unordered pair is chosen once, so the 18 paths for four initial lineages
are the actual equally likely Kingman merger histories. -/
def rootHistories : ℕ → List GeneTree → List GeneTree
  | 0, xs => if xs.length = 1 then xs else []
  | k + 1, xs => if xs.length = 1 then xs else (mergeSteps xs).flatMap (rootHistories k)

def a : GeneTree := .leaf 0
def b : GeneTree := .leaf 1
def c : GeneTree := .node (.leaf 2) (.leaf 3)
def d : GeneTree := .node (.leaf 4) (.leaf 5)

def branchForest (species : Fin 2) (leftMerged rightMerged : Bool) : List GeneTree :=
  let pairL := if species = 0 then (a, b) else (a, c)
  let pairR := if species = 0 then (c, d) else (b, d)
  (if leftMerged then [.node pairL.1 pairL.2] else [pairL.1, pairL.2]) ++
  (if rightMerged then [.node pairR.1 pairR.2] else [pairR.1, pairR.2])

def historyCount (species : Fin 2) (l r : Bool) (g : Fin 3) : ℕ :=
  ((rootHistories 3 (branchForest species l r)).filter fun t => unrootedSplits t = gene g).length

def historyTotal (species : Fin 2) (l r : Bool) : ℕ :=
  (rootHistories 3 (branchForest species l r)).length

noncomputable section

def historyProbability (species : Fin 2) (l r : Bool) (g : Fin 3) : ℝ :=
  (historyCount species l r g : ℝ) / historyTotal species l r

def bernoulli (survival : ℝ) (merged : Bool) : ℝ :=
  if merged then 1 - survival else survival

def protectedMass (species : Fin 2) (z w : ℝ) (g : Fin 3) : ℝ :=
  ∑ l : Bool, ∑ r : Bool,
    bernoulli z l * bernoulli w r * historyProbability species l r g

def protectedGain (species : Fin 2) (z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) : ℝ :=
  ∑ g : Fin 3, protectedMass species z w g *
    (if species = 0 then expectedGap (K g) g else -expectedGap (K g) g)

def gainFormula (m M u : ℝ) : ℝ := 4 * ((M + 2*m)*u/3 - m)

def selectedSurvival (m M : ℝ) : ℝ := (M + 5*m) / (2*(M + 2*m))

def leftSurvival (u : ℝ) : ℝ := (1+u)/2

def rightSurvival (u : ℝ) : ℝ := 2*u/(1+u)

/-- Independent failures of the two long cherry branches have probability
2*epsilon-epsilon^2. The value b is their conditional mean score difference. -/
def finiteGain (epsilon protectedMean b : ℝ) : ℝ :=
  (1-epsilon)^2 * protectedMean + (2*epsilon-epsilon^2) * b

def badMean {Ω : Type*} [Fintype Ω] (species : Fin 2) (mu : Ω → ℝ)
    (G : Ω → SplitTree) : ℝ :=
  ∑ i, mu i * (if species = 0 then
    (score (gene 1) (G i) : ℝ) - score (gene 0) (G i)
    else (score (gene 0) (G i) : ℝ) - score (gene 1) (G i))

def modelGain {Ω : Type*} [Fintype Ω] (species : Fin 2) (z w epsilon : ℝ)
    (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree) : ℝ :=
  finiteGain epsilon (protectedGain species z w K) (badMean species mu G)

end

end SizeContraction

namespace SizeContractionChallenge
open SizeContraction

theorem quartet_count : quartetMasks.card = 15 := by
  sorry

theorem score_le_fifteen (S G : SplitTree) : score S G ≤ 15 := by
  sorry

theorem arbitrary_score_gap_lower (S R G : SplitTree) :
    (-15 : ℝ) ≤ (score R G : ℝ) - score S G := by
  sorry

theorem literal_gap_table : ∀ (g : Fin 3) (mask : Fin 8),
    gap g mask = if mask.val.testBit 2 then
      (if g = 0 then -4 else if g = 1 then 4 else 0) else 0 := by
  sorry

theorem kingman_history_counts : ∀ (s : Fin 2) (l r : Bool) (g : Fin 3),
    historyCount s l r g =
      if l = false ∧ r = false then 6
      else if g.val = s.val then (if l = true ∧ r = true then 1 else 3) else 0 := by
  sorry

theorem kingman_history_totals : ∀ (s : Fin 2) (l r : Bool),
    historyTotal s l r = if l = false ∧ r = false then 18
      else if l = true ∧ r = true then 1 else 3 := by
  sorry

theorem root_histories_exhaustive : ∀ (s : Fin 2) (l r : Bool),
    historyCount s l r 0 + historyCount s l r 1 + historyCount s l r 2 =
      historyTotal s l r := by
  sorry

theorem protected_mass_zero (z w : ℝ) (g : Fin 3) :
    protectedMass 0 z w g = if g = 0 then 1-2*z*w/3 else z*w/3 := by
  sorry

theorem protected_mass_one (z w : ℝ) (g : Fin 3) :
    protectedMass 1 z w g = if g = 1 then 1-2*z*w/3 else z*w/3 := by
  sorry

theorem protected_gain_zero (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 0 z w K = gainFormula p q (z*w) := by
  sorry

theorem protected_gain_one (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 1 z w K = gainFormula q p (z*w) := by
  sorry

theorem selected_survival_range (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 := by
  sorry

theorem selected_gain (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    gainFormula m M (selectedSurvival m M) = 2*(M-m)/3 := by
  sorry

theorem positive_survival_factorization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < leftSurvival u ∧ leftSurvival u < 1 ∧
    0 < rightSurvival u ∧ rightSurvival u < 1 ∧
    leftSurvival u * rightSurvival u = u := by
  sorry

theorem finite_positive_branches (u epsilon : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (he0 : 0 < epsilon) (he1 : epsilon < 1) :
    ∃ t r L : ℝ, 0 < t ∧ 0 < r ∧ 0 < L ∧
      Real.exp (-t) = leftSurvival u ∧ Real.exp (-r) = rightSurvival u ∧
      Real.exp (-L) = epsilon ∧ Real.exp (-t)*Real.exp (-r) = u := by
  sorry

theorem finite_gain_bound (delta b : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hb : -15 ≤ b) :
    delta/2 < finiteGain (delta/1000) (2*delta/3) b := by
  sorry

theorem deterministic_finite_gap (b : ℝ) (hb : -15 ≤ b) :
    (3/10 : ℝ) < finiteGain (1/1000) (1/3) b := by
  sorry

theorem deterministic_protected_gap : gainFormula 0 1 (1/4) = (1/3 : ℝ) := by
  sorry

theorem unequal_marginals_witness (m M b : ℝ) (hm : 0 ≤ m) (hlt : m < M)
    (hM : M ≤ 1) (hb : -15 ≤ b) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 ∧
    0 < (M-m)/1000 ∧ (M-m)/1000 < 1 ∧
    (M-m)/2 < finiteGain ((M-m)/1000)
      (gainFormula m M (selectedSurvival m M)) b := by
  sorry

theorem finite_model_witness_zero {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival p q)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (q-p)/2 < modelGain 0 z w ((q-p)/1000) K mu G := by
  sorry

theorem finite_model_witness_one {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hq0 : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival q p)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (p-q)/2 < modelGain 1 z w ((p-q)/1000) K mu G := by
  sorry

theorem positive_gap_stable (population empirical : ℝ) (hp : 0 < population)
    (he : |empirical-population| < population/2) : 0 < empirical := by
  sorry

end SizeContractionChallenge
