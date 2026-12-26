import Mathlib

/-! Explicit four-lineage history integrals. No score ordering is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapse

abbrev Weight := ℝ → ℝ≥0∞

inductive GeneTree where
  | leaf : Nat → GeneTree
  | fork : GeneTree → GeneTree → GeneTree
deriving DecidableEq

def GeneTree.leaves : GeneTree → Finset Nat
  | .leaf a => {a}
  | .fork l r => l.leaves ∪ r.leaves

def GeneTree.hasClade (s : Finset Nat) : GeneTree → Bool
  | .leaf a => decide ({a} = s)
  | .fork l r => decide (l.leaves ∪ r.leaves = s) || l.hasClade s || r.hasClade s

def GeneTree.quartet (g : GeneTree) : Fin 3 :=
  if g.hasClade {0, 1} || g.hasClade {2, 3} then 0
  else if g.hasClade {0, 2} || g.hasClade {1, 3} then 1 else 2

def fourLabels (p : Fin 6) : Nat × Nat × Nat × Nat :=
  match p.val with
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 2, 1, 3)
  | 2 => (0, 3, 1, 2)
  | 3 => (1, 2, 0, 3)
  | 4 => (1, 3, 0, 2)
  | _ => (2, 3, 0, 1)

/-- First pair `p`; second pair 0 joins its complement, 1/2 joins one remaining leaf. -/
def geneHistory (p : Fin 6) (j : Fin 3) : GeneTree :=
  let (a,b,c,d) := fourLabels p
  let cherry := GeneTree.fork (.leaf a) (.leaf b)
  if j = 0 then .fork cherry (.fork (.leaf c) (.leaf d))
  else if j = 1 then .fork (.fork cherry (.leaf c)) (.leaf d)
  else .fork (.fork cherry (.leaf d)) (.leaf c)

def pairTopology (p : Fin 6) : Fin 3 :=
  match p.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 0

def abcPair (p : Fin 3) : Fin 6 :=
  match p.val with | 0 => 0 | 1 => 1 | _ => 3

def survival (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-r * t))

def avg (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, h x ∂ProbabilityTheory.expMeasure r

def initialAvg (t : ℝ) (h : Weight) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 t, h x ∂ProbabilityTheory.expMeasure 1

/-- Root waiting time for three lineages; the extra root wait is needed for a balanced genealogy. -/
def rootChoice (j : Fin 3) (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  if j = 0 then avg 3 (fun x => avg 1 (fun z => h (r + x + 2*z)))
  else avg 3 (fun x => h (r + x))

def rootContinuation (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * ∑ j : Fin 3, rootChoice j r h

/-- Eighteen actual ranked coalescent histories after four lineages enter the root. -/
def rootScore (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  (1/18 : ℝ≥0∞) * ∑ p : Fin 6, ∑ j : Fin 3,
    if (geneHistory p j).quartet = q then rootChoice j 0 h else 0

/-- Uniform first pair among the three lineages a,b,c. -/
def abcAverage (q : Fin 3) (v : ℝ≥0∞) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * ∑ p : Fin 3, if pairTopology (abcPair p) = q then v else 0

def afterFirst (t r : ℝ) (h : Weight) : ℝ≥0∞ :=
  initialAvg t (fun y => h (r+y)) + survival 1 t * rootContinuation (r+t) h

/-- Three-lineage epoch of length t, conditioned on no earlier a,b coalescence. -/
def caterpillarBackground (t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 3 t * rootScore q h +
  (∫⁻ x in Ioo 0 t, abcAverage q (afterFirst (t-x) 0 h)
    ∂ProbabilityTheory.expMeasure 3)

def caterpillarEarly (s t : ℝ) (h : Weight) : ℝ≥0∞ :=
  initialAvg s (fun u => afterFirst t (s-u) h)

def caterpillarScore (s t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 1 s * caterpillarBackground t q h +
  if q = 0 then caterpillarEarly s t h else 0

def balancedEarly (s t : ℝ) (h : Weight) : ℝ≥0∞ :=
  survival 1 t * initialAvg s (fun u => rootContinuation (s-u) h) +
  survival 1 s * initialAvg t (fun v => rootContinuation (t-v) h) +
  initialAvg s (fun u => initialAvg t (fun v =>
    avg 1 (fun z => h (s+t-u-v+2*z))))

def balancedScore (s t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 1 (s+t) * rootScore q h +
  if q = 0 then balancedEarly s t h else 0

def thresholdWeight (τ : ℝ) : Weight := fun l => if τ ≤ l then 1 else 0
def poissonWeight (rate : ℝ) : Weight := fun l => ENNReal.ofReal (1 - Real.exp (-rate*l))

def tailPositive (h : Weight) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ η : ℝ≥0∞, 0 < η ∧ ∀ l : ℝ, K ≤ l → η ≤ h l

def rootWitness (K : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * (η * ProbabilityTheory.expMeasure 1 (Ioo (K+1) (K+2))) *
    ProbabilityTheory.expMeasure 3 (Ioo 0 1)

def collapseProbability (rate l : ℝ) : ℝ := Real.exp (-rate*l)
def pathUnresolved (c : ℝ → ℝ) (ls : List ℝ) : ℝ := (ls.map c).prod
def subdivisionCompatible (c : ℝ → ℝ) : Prop :=
  ∀ ls : List ℝ, (∀ l ∈ ls, 0 ≤ l) → pathUnresolved c ls = c ls.sum

/-! A finite full-genealogy skeleton. `none` is an auxiliary-only carrier;
`some i` is the carrier of focal taxon i. Edge lengths are full edges, not
the total length of the induced quartet path. -/
inductive CarrierTree where
  | tip : Option (Fin 4) → CarrierTree
  | join : ℝ → CarrierTree → ℝ → CarrierTree → CarrierTree

def CarrierTree.focalCount : CarrierTree → Nat
  | .tip none => 0
  | .tip (some _) => 1
  | .join _ l _ r => l.focalCount + r.focalCount

def CarrierTree.focalSet : CarrierTree → Finset (Fin 4)
  | .tip none => ∅
  | .tip (some a) => {a}
  | .join _ l _ r => l.focalSet ∪ r.focalSet

def CarrierTree.rename (p : Equiv.Perm (Fin 4)) : CarrierTree → CarrierTree
  | .tip a => .tip (a.map p)
  | .join x l y r => .join x (l.rename p) y (r.rename p)

def CarrierTree.cluster (s : Finset (Fin 4)) : CarrierTree → Prop
  | .tip a => (CarrierTree.tip a).focalSet = s
  | .join x l y r => (CarrierTree.join x l y r).focalSet = s ∨ l.cluster s ∨ r.cluster s

def CarrierTree.displays (t : CarrierTree) (a b c d : Fin 4) : Prop :=
  t.cluster {a,b} ∨ t.cluster {c,d}

/-- All rooted edges carrying exactly two focal descendants. -/
def CarrierTree.innerEdges : CarrierTree → List ℝ
  | .tip _ => []
  | .join x l y r =>
      (if l.focalCount = 2 then [x] else []) ++ l.innerEdges ++
      (if r.focalCount = 2 then [y] else []) ++ r.innerEdges

/-- Suppress the actual full-genealogy root: when it splits 2+2, its two
incident edges become one full unrooted edge of summed length. -/
def CarrierTree.pathEdges : CarrierTree → List ℝ
  | .tip _ => []
  | .join x l y r =>
      if l.focalCount = 2 ∧ r.focalCount = 2 then
        l.innerEdges ++ r.innerEdges ++ [x+y]
      else (CarrierTree.join x l y r).innerEdges

/-- Replace a focal singleton carrier by its earlier descendant genealogy. -/
def CarrierTree.inflate (decoration : Fin 4 → CarrierTree) : CarrierTree → CarrierTree
  | .tip none => .tip none
  | .tip (some a) => decoration a
  | .join x l y r => .join x (l.inflate decoration) y (r.inflate decoration)

/-- Change only edge lengths whose descendant side contains at most one
focal taxon. Such edges can cross the carrier-exchange boundary. -/
def CarrierTree.changeOuter (f : List Bool → ℝ → ℝ) : CarrierTree → CarrierTree
  | .tip a => .tip a
  | .join x l y r =>
      .join (if l.focalCount ≤ 1 then f [false] x else x)
        (l.changeOuter (fun address z => f (false :: address) z))
        (if r.focalCount ≤ 1 then f [true] y else y)
        (r.changeOuter (fun address z => f (true :: address) z))

def fullThresholdWeight (τ : ℝ) (ls : List ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ l ∈ ls, τ ≤ l then 1 else 0

def carrierSwapBC : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def carrierSwapAC : Equiv.Perm (Fin 4) := Equiv.swap 0 2

end ProjectiveCollapse
