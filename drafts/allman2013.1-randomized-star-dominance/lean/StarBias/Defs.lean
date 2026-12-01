module
public import Mathlib

/-! Canonical definitions. These definitions are copied exactly into the standalone Challenge.
The finite Kingman event presentation follows the previously developed NormalizedMDC package;
the actual rooted-tree STAR distances and two UPGMA steps are defined here independently. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace StarBias
open scoped BigOperators

inductive Tree where
  | leaf : ℕ → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq, Repr
open Tree

def leaves : Tree → Finset ℕ
  | leaf i => {i}
  | node l r => leaves l ∪ leaves r

def clades : Tree → List (Finset ℕ)
  | leaf _ => []
  | node l r => leaves (node l r) :: (clades l ++ clades r)

def properClades : Tree → Finset (Finset ℕ)
  | leaf _ => ∅
  | node l r => (clades l ++ clades r).toFinset

/-- Root-to-MRCA edge count, evaluated only for distinct leaves present in the tree. -/
def mrcaDepth (i j : ℕ) : Tree → ℕ
  | leaf _ => 0
  | node l r =>
    if i ∈ leaves l ∧ j ∈ leaves l then 1 + mrcaDepth i j l
    else if i ∈ leaves r ∧ j ∈ leaves r then 1 + mrcaDepth i j r
    else 0

/-- All fifteen rooted binary topologies; indices 0 and 12 are the two canonical shapes. -/
def quartet : Fin 15 → Tree := ![
  node (node (node (leaf 0) (leaf 1)) (leaf 2)) (leaf 3),
  node (node (node (leaf 0) (leaf 1)) (leaf 3)) (leaf 2),
  node (node (node (leaf 0) (leaf 2)) (leaf 1)) (leaf 3),
  node (node (node (leaf 0) (leaf 2)) (leaf 3)) (leaf 1),
  node (node (node (leaf 0) (leaf 3)) (leaf 1)) (leaf 2),
  node (node (node (leaf 0) (leaf 3)) (leaf 2)) (leaf 1),
  node (node (node (leaf 1) (leaf 2)) (leaf 0)) (leaf 3),
  node (node (node (leaf 1) (leaf 2)) (leaf 3)) (leaf 0),
  node (node (node (leaf 1) (leaf 3)) (leaf 0)) (leaf 2),
  node (node (node (leaf 1) (leaf 3)) (leaf 2)) (leaf 0),
  node (node (node (leaf 2) (leaf 3)) (leaf 0)) (leaf 1),
  node (node (node (leaf 2) (leaf 3)) (leaf 1)) (leaf 0),
  node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3)),
  node (node (leaf 0) (leaf 2)) (node (leaf 1) (leaf 3)),
  node (node (leaf 0) (leaf 3)) (node (leaf 1) (leaf 2))]

/-- A candidate first cherry followed by its two complementary singleton leaves. -/
def split : Fin 6 → (ℕ × ℕ) × (ℕ × ℕ) :=
  ![((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)),
    ((1,2),(0,3)), ((1,3),(0,2)), ((2,3),(0,1))]

abbrev Affine := ℚ × ℚ

def addForm (p q : Affine) : Affine := (p.1 + q.1, p.2 + q.2)
def halfForm (p : Affine) : Affine := (p.1 / 2, p.2 / 2)
def evalQ (p : Affine) (a : ℚ) : ℚ := p.1 + p.2 * a
def evalR (p : Affine) (a : ℝ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * a

/-- Half the STAR distance under numbering (1,a,0), as an affine function of a. -/
def distanceForm (g : Fin 15) (i j : ℕ) : Affine :=
  match mrcaDepth i j (quartet g) with
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (0,0)

/-- For two loci, the mean of their full STAR distances is the sum of half-distances. -/
def empiricalForm (g h : Fin 15) (i j : ℕ) : Affine :=
  addForm (distanceForm g i j) (distanceForm h i j)

def firstForm (g h : Fin 15) (p : Fin 6) : Affine :=
  empiricalForm g h (split p).1.1 (split p).1.2

/-- Three remaining UPGMA distances after the indicated first cherry is merged. -/
def secondForm (g h : Fin 15) (p : Fin 6) : Fin 3 → Affine :=
  let i := (split p).1.1; let j := (split p).1.2
  let k := (split p).2.1; let l := (split p).2.2
  ![halfForm (addForm (empiricalForm g h i k) (empiricalForm g h j k)),
    halfForm (addForm (empiricalForm g h i l) (empiricalForm g h j l)),
    empiricalForm g h k l]

/-- Resulting rooted topology for a first and second merge; the final merge is forced. -/
def outputTree (p : Fin 6) : Fin 3 → Tree :=
  let i := leaf (split p).1.1; let j := leaf (split p).1.2
  let k := leaf (split p).2.1; let l := leaf (split p).2.2
  ![node (node (node i j) k) l, node (node (node i j) l) k,
    node (node i j) (node k l)]

def «matches» (p : Fin 6) (q : Fin 3) (t : Fin 15) : Bool :=
  decide (properClades (outputTree p q) = properClades (quartet t))

def minQ {n : ℕ} (s : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j, s i ≤ s j)

noncomputable def minR {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, s i ≤ s j)

def tieQ {n : ℕ} (M : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ M then 1 / (M.card : ℚ) else 0

noncomputable def tieR {n : ℕ} (M : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ M then 1 / (M.card : ℝ) else 0

/-- Exact randomized UPGMA: independently choose uniformly among all minimizing
cluster pairs at each stage. The input gene topologies themselves are fixed. -/
def kernelQ (a : ℚ) (g h t : Fin 15) : ℚ :=
  ∑ p : Fin 6, tieQ (minQ (fun z => evalQ (firstForm g h z) a)) p *
    ∑ q : Fin 3, tieQ (minQ (fun z => evalQ (secondForm g h p z) a)) q *
      if «matches» p q t then 1 else 0

noncomputable def kernel (a : ℝ) (g h t : Fin 15) : ℝ :=
  ∑ p : Fin 6, tieR (minR (fun z => evalR (firstForm g h z) a)) p *
    ∑ q : Fin 3, tieR (minR (fun z => evalR (secondForm g h p z) a)) q *
      if «matches» p q t then 1 else 0

/-- Complete output-equivalence classes: 0, low, standard, mid, 2/3, high, 1. -/
def representative : Fin 7 → ℚ := ![0, 1/4, 1/2, 3/5, 2/3, 3/4, 1]

def Class (a : ℝ) : Fin 7 → Prop :=
  ![a = 0, 0 < a ∧ a < 1/2, a = 1/2, 1/2 < a ∧ a < 2/3,
    a = 2/3, 2/3 < a ∧ a < 1, a = 1]

def lower : Fin 5 → ℚ := ![0, 1/3, 1/2, 2/3, 3/4]
def upper : Fin 5 → ℚ := ![1/3, 1/2, 2/3, 3/4, 1]
def refinedClass : Fin 5 → Fin 7 := ![1,1,3,5,5]

def NoCross (l u : ℚ) (p q : Affine) : Prop :=
  0 ≤ (evalQ p l - evalQ q l) * (evalQ p u - evalQ q u)

/-- Root-population expectation from three lineages, each first pair equiprobable. -/
def finish3 (u v w : Tree) (f : Tree → ℝ) : ℝ :=
  (f (node (node u v) w) + f (node (node u w) v) + f (node (node v w) u)) / 3

/-- Four-lineage Kingman root population: first choose one of the six pairs. -/
def finish4 (u v w z : Tree) (f : Tree → ℝ) : ℝ :=
  (finish3 (node u v) w z f + finish3 (node u w) v z f +
   finish3 (node u z) v w f + finish3 (node v w) u z f +
   finish3 (node v z) u w f + finish3 (node w z) u v f) / 6

/-- Finite Kingman presentation on (((0,1):x,2):y,3), X=exp(-x), Y=exp(-y).
These event weights are the usual two- and three-lineage transition probabilities. -/
def catMSC (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y) * f (node (node (node A B) C) D) +
  (1-X)*Y * finish3 (node A B) C D f +
  X*Y^3 * finish4 A B C D f +
  X*(Y-Y^3)/2 * (finish3 (node A B) C D f +
    finish3 (node A C) B D f + finish3 (node B C) A D f) +
  X*(2-3*Y+Y^3)/6 * (f (node (node (node A B) C) D) +
    f (node (node (node A C) B) D) + f (node (node (node B C) A) D))

def balMSC (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y)*f (node (node A B) (node C D)) +
  (1-X)*Y*finish3 (node A B) C D f +
  X*(1-Y)*finish3 A B (node C D) f + X*Y*finish4 A B C D f

def topologyEvent (g : Fin 15) (t : Tree) : ℝ :=
  if properClades t = properClades (quartet g) then 1 else 0

def catLaw (X Y : ℝ) (g : Fin 15) : ℝ := catMSC X Y (topologyEvent g)
def balLaw (X Y : ℝ) (g : Fin 15) : ℝ := balMSC X Y (topologyEvent g)

/-- Two independently sampled loci, with the same explicitly given categorical law. -/
def success (c : Fin 7) (law : Fin 15 → ℝ) (target : Fin 15) : ℝ :=
  ∑ g : Fin 15, ∑ h : Fin 15,
    law g * law h * (kernelQ (representative c) g h target : ℝ)

def catSuccess (c : Fin 7) (X Y : ℝ) : ℝ := success c (catLaw X Y) 0
def balSuccess (c : Fin 7) (X Y : ℝ) : ℝ := success c (balLaw X Y) 12

def WeightLaw (w : Fin 7 → ℝ) : Prop := (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1

def weightedCat (w : Fin 7 → ℝ) (X Y : ℝ) : ℝ := ∑ c, w c * catSuccess c X Y
def weightedBal (w : Fin 7 → ℝ) (X Y : ℝ) : ℝ := ∑ c, w c * balSuccess c X Y

def DominatesStandard (w : Fin 7 → ℝ) : Prop :=
  ∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
    catSuccess 2 X Y ≤ weightedCat w X Y ∧
    balSuccess 2 X Y ≤ weightedBal w X Y

/-- The complete cone condition within normalized class distributions. -/
def Cone (w : Fin 7 → ℝ) : Prop :=
  w 0 = 0 ∧ w 6 = 0 ∧ 2 * w 1 = w 3 + w 4 + w 5

def standardWeights : Fin 7 → ℝ := ![0,0,1,0,0,0,0]
def middleWeights : Fin 7 → ℝ := ![0,1/3,0,2/3,0,0,0]
def tieWeights : Fin 7 → ℝ := ![0,1/3,0,0,2/3,0,0]
def optimalWeights : Fin 7 → ℝ := ![0,1/3,0,0,0,2/3,0]

def gainA (X Y : ℝ) : ℝ := X * (1-X) * Y * (Y^3 - 3*Y^2 + 3) / 81

def gainB (X Y : ℝ) : ℝ :=
  X * Y^2 * (1-Y) * (6 - X*(Y^3 + Y^2 - Y + 3)) / 54

/-- The twenty-four bijective permutations of four leaf names. -/
def permutation : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],
  ![0,1,3,2],
  ![0,2,1,3],
  ![0,2,3,1],
  ![0,3,1,2],
  ![0,3,2,1],
  ![1,0,2,3],
  ![1,0,3,2],
  ![1,2,0,3],
  ![1,2,3,0],
  ![1,3,0,2],
  ![1,3,2,0],
  ![2,0,1,3],
  ![2,0,3,1],
  ![2,1,0,3],
  ![2,1,3,0],
  ![2,3,0,1],
  ![2,3,1,0],
  ![3,0,1,2],
  ![3,0,2,1],
  ![3,1,0,2],
  ![3,1,2,0],
  ![3,2,0,1],
  ![3,2,1,0]]

def relabelTree (p : Fin 24) : Tree → Tree
  | leaf i => leaf (permutation p (Fin.ofNat 4 i)).val
  | node l r => node (relabelTree p l) (relabelTree p r)

/-- Canonical topology index after leaf relabeling, checked against the actual trees. -/
def relabelIndex : Fin 24 → Fin 15 → Fin 15 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],
  ![1,0,4,5,2,3,8,9,6,7,10,11,12,14,13],
  ![2,3,0,1,5,4,6,7,10,11,8,9,13,12,14],
  ![3,2,5,4,0,1,10,11,6,7,8,9,13,14,12],
  ![4,5,1,0,3,2,8,9,10,11,6,7,14,12,13],
  ![5,4,3,2,1,0,10,11,8,9,6,7,14,13,12],
  ![0,1,6,7,8,9,2,3,4,5,11,10,12,14,13],
  ![1,0,8,9,6,7,4,5,2,3,11,10,12,13,14],
  ![6,7,0,1,9,8,2,3,11,10,4,5,14,12,13],
  ![7,6,9,8,0,1,11,10,2,3,4,5,14,13,12],
  ![8,9,1,0,7,6,4,5,11,10,2,3,13,12,14],
  ![9,8,7,6,1,0,11,10,4,5,2,3,13,14,12],
  ![2,3,6,7,10,11,0,1,5,4,9,8,13,14,12],
  ![3,2,10,11,6,7,5,4,0,1,9,8,13,12,14],
  ![6,7,2,3,11,10,0,1,9,8,5,4,14,13,12],
  ![7,6,11,10,2,3,9,8,0,1,5,4,14,12,13],
  ![10,11,3,2,7,6,5,4,9,8,0,1,12,13,14],
  ![11,10,7,6,3,2,9,8,5,4,0,1,12,14,13],
  ![4,5,8,9,10,11,1,0,3,2,7,6,14,13,12],
  ![5,4,10,11,8,9,3,2,1,0,7,6,14,12,13],
  ![8,9,4,5,11,10,1,0,7,6,3,2,13,14,12],
  ![9,8,11,10,4,5,7,6,1,0,3,2,13,12,14],
  ![10,11,5,4,9,8,3,2,7,6,1,0,12,14,13],
  ![11,10,9,8,5,4,7,6,3,2,1,0,12,13,14]]

def shapeTarget : Fin 2 → Fin 15 := ![0,12]

/-- The literal expectation after relabeling each sampled gene tree and the target. -/
def renamedSuccess (p : Fin 24) (c : Fin 7) (law : Fin 15 → ℝ) (s : Fin 2) : ℝ :=
  ∑ g : Fin 15, ∑ h : Fin 15,
    law g * law h * (kernelQ (representative c) (relabelIndex p g)
      (relabelIndex p h) (relabelIndex p (shapeTarget s)) : ℝ)

-- END SHARED DEFINITIONS
end StarBias
