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
