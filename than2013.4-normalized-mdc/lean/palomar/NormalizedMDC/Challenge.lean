module

public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

/-! An exact finite-event presentation of the four-taxon Kingman MSC. -/
@[expose] public section

noncomputable section

namespace NormalizedMDC

inductive Tree where
  | leaf : ℕ → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq, Repr

open Tree

def leaves : Tree → Finset ℕ
  | leaf a => {a}
  | node l r => leaves l ∪ leaves r

def clades : Tree → List (Finset ℕ)
  | leaf _ => []
  | node l r => leaves (node l r) :: (clades l ++ clades r)

def properClades : Tree → List (Finset ℕ)
  | leaf _ => []
  | node l r => clades l ++ clades r

def cover (t : Tree) (C : Finset ℕ) : ℕ :=
  if leaves t ⊆ C then 1 else
  match t with
  | leaf _ => 0
  | node l r => cover l C + cover r C

/-- Sum of extra lineages entering the non-root internal species branches. -/
def dc (g s : Tree) : ℕ :=
  ((properClades s).map (fun C => cover g C - 1)).sum

def balanced : Tree → Bool
  | node (node _ _) (node _ _) => true
  | _ => false

/-- Representatives of all 15 rooted binary labeled quartet topologies. -/
def quartet : Fin 15 → Tree := ![
  node (node (node (leaf 2) (leaf 3)) (leaf 1)) (leaf 0),
  node (node (node (leaf 1) (leaf 2)) (leaf 3)) (leaf 0),
  node (node (node (leaf 1) (leaf 3)) (leaf 2)) (leaf 0),
  node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3)),
  node (node (leaf 0) (leaf 2)) (node (leaf 1) (leaf 3)),
  node (node (leaf 0) (leaf 3)) (node (leaf 1) (leaf 2)),
  node (node (node (leaf 1) (leaf 2)) (leaf 0)) (leaf 3),
  node (node (node (leaf 0) (leaf 1)) (leaf 2)) (leaf 3),
  node (node (node (leaf 0) (leaf 2)) (leaf 1)) (leaf 3),
  node (node (node (leaf 1) (leaf 3)) (leaf 0)) (leaf 2),
  node (node (node (leaf 0) (leaf 1)) (leaf 3)) (leaf 2),
  node (node (node (leaf 0) (leaf 3)) (leaf 1)) (leaf 2),
  node (node (node (leaf 2) (leaf 3)) (leaf 0)) (leaf 1),
  node (node (node (leaf 0) (leaf 2)) (leaf 3)) (leaf 1),
  node (node (node (leaf 0) (leaf 3)) (leaf 2)) (leaf 1)]

def trueTree : Fin 15 := 7
def rivalTree : Fin 15 := 3

def diameter (g : Fin 15) : ℕ := Finset.univ.sup (fun s => dc (quartet g) (quartet s))

def geneWeight (a b : ℝ) (g : Tree) : ℝ := if balanced g then b else a

/-- Root-population expectation from three lineages: each first pair has probability 1/3. -/
def finish3 (u v w : Tree) (f : Tree → ℝ) : ℝ :=
  (f (node (node u v) w) + f (node (node u w) v) + f (node (node v w) u)) / 3

/-- Root-population expectation from four lineages: each first pair has probability 1/6. -/
def finish4 (u v w z : Tree) (f : Tree → ℝ) : ℝ :=
  (finish3 (node u v) w z f + finish3 (node u w) v z f +
   finish3 (node u z) v w f + finish3 (node v w) u z f +
   finish3 (node v z) u w f + finish3 (node w z) u v f) / 6

/-- Exact finite-event MSC expectation on (((0,1),2),3).
`X = exp(-x)` and `Y = exp(-y)` are survival probabilities on its two internal branches.
For three entering lineages: no merge has weight Y^3; each specified single first merge
has weight (Y-Y^3)/2; each specified fully coalesced triple has weight (2-3Y+Y^3)/6.
-/
def msc (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y) * f (node (node (node A B) C) D) +
  (1-X)*Y * finish3 (node A B) C D f +
  X*Y^3 * finish4 A B C D f +
  X*(Y-Y^3)/2 * (finish3 (node A B) C D f +
    finish3 (node A C) B D f + finish3 (node B C) A D f) +
  X*(2-3*Y+Y^3)/6 * (f (node (node (node A B) C) D) +
    f (node (node (node A C) B) D) + f (node (node (node B C) A) D))

def score (X Y a b : ℝ) (s : Fin 15) : ℝ :=
  msc X Y (fun g => geneWeight a b g * (dc g (quartet s) : ℝ))

def normalizedScore (X Y : ℝ) (s : Fin 15) : ℝ := score X Y (1/3) (1/2) s

def phase (X Y a b : ℝ) : ℝ :=
  a * (5*X*Y^3 + 6*X*Y + 12*Y - 18) + b * (-X*Y^3 - 3*X*Y + 6*Y)

def normalizedPhase (X Y : ℝ) : ℝ := 7*X*Y^3 + 3*X*Y + 42*Y - 36

def standardPhase (X Y : ℝ) : ℝ := 4*X*Y^3 + 3*X*Y + 18*Y - 18

def preferred (s : Fin 15) : Fin 15 :=
  if balanced (quartet s) then rivalTree else trueTree

/-- Positive certificates for the difference from the best candidate of the same shape. -/
def preferredGap (X Y a b : ℝ) : Fin 15 → ℝ :=
  let g0 := a*((1-X)*(3+Y+Y^3)+(1-Y)*(Y^2+Y+6))/3
  let g1 := a*((1-X)*(8+Y+Y^3)+(1-Y)*(Y^2+Y+10))/6 + b*Y*(1-X)/3
  let g2 := g0 + b*Y*(1-X)/3
  let gb := (1-X)*(a*(3-Y)+2*b*Y)/3
  let g6 := (1-X)*(a*(3-Y)+b*Y)/3
  let g9 := a*((1-X)*(Y^3+Y)+(1-Y)*(Y^2+Y+6))/3 + b*Y*(1-X)/3
  let g10 := a*(1-Y)*(X*Y^2+X*Y+4*X+6)/6
  ![g0,g1,g2,0,gb,gb,g6,0,g6,g9,g10,g9,g0,g1,g2]

def IsMinimizer (X Y a b : ℝ) (s : Fin 15) : Prop :=
  ∀ t, score X Y a b s ≤ score X Y a b t

end NormalizedMDC

namespace NormalizedMDC
open Tree

/-- The correction uses weights 2 and 3 for caterpillar and balanced gene trees,
and 4 and 5 for caterpillar and balanced candidate species trees. -/
def correctedLoss (g : Tree) (s : Fin 15) : ℝ :=
  geneWeight 2 3 g * (if balanced (quartet s) then 5 else 4) * (dc g (quartet s) : ℝ)

def correctedScore (X Y : ℝ) (s : Fin 15) : ℝ := msc X Y (fun g => correctedLoss g s)

/-- Finite Kingman event law on the balanced species tree ((0,1),(2,3)). -/
def mscBalanced (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y) * f (node (node A B) (node C D)) +
  (1-X)*Y * finish3 (node A B) C D f +
  X*(1-Y) * finish3 (node C D) A B f +
  X*Y * finish4 A B C D f

def correctedBalancedScore (X Y : ℝ) (s : Fin 15) : ℝ :=
  mscBalanced X Y (fun g => correctedLoss g s)


end NormalizedMDC

namespace NormalizedMDC

def twoSidedCatScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) * score X Y a b s

def twoSidedBalScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) *
    mscBalanced X Y (fun g => geneWeight a b g * (dc g (quartet s) : ℝ))


end NormalizedMDC

namespace NormalizedMDC
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

def catProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18,
  Y*(6-3*X-X*Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*(Y^3-6*Y+6)/18,
  (X*Y^3+6*X*Y-12*X-12*Y+18)/18,
  X*(Y^3-6*Y+6)/18,
  X*Y^3/18,
  Y*(6-3*X-2*X*Y^2)/18,
  X*Y^3/18,
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18]

def balProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*(1-Y)+(1-X)*Y/3+X*(1-Y)/3+X*Y/9,
  X*Y/9,
  X*Y/9,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18]

def empiricalCorrected {Ω : Type*} (G : ℕ → Ω → Fin 15)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n, correctedLoss (quartet (G i ω)) s) / n

def empiricalWeighted {Ω : Type*} (G : ℕ → Ω → Fin 15) (a b : ℝ)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n,
    geneWeight a b (quartet (G i ω)) * (dc (quartet (G i ω)) (quartet s) : ℝ)) / n


end NormalizedMDC

namespace NormalizedMDCChallenge
open NormalizedMDC
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem universal_witness (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    score (9/10) (9/10) a b rivalTree < score (9/10) (9/10) a b trueTree := by
  sorry

theorem true_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b trueTree ↔ phase X Y a b ≤ 0 := by
  sorry

theorem rival_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b rivalTree ↔ 0 ≤ phase X Y a b := by
  sorry

theorem normalization_expands (X Y : ℝ) (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hs : 0 ≤ standardPhase X Y) :
    0 < normalizedPhase X Y := by
  sorry

theorem normalization_strictly_expands :
    standardPhase (4/5) (4/5) < 0 ∧ 0 < normalizedPhase (4/5) (4/5) := by
  sorry

theorem corrected_cat_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedScore X Y s ≤ correctedScore X Y t) ↔ s = trueTree := by
  sorry

theorem corrected_bal_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedBalancedScore X Y s ≤ correctedBalancedScore X Y t) ↔ s = rivalTree := by
  sorry

theorem shape_weight_classification (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedCatScore X Y a b c trueTree ≤ twoSidedCatScore X Y a b c s) ∧
     (∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedBalScore X Y a b c rivalTree ≤ twoSidedBalScore X Y a b c s)) ↔
      c = 4/5 ∧ 2*b = 3*a := by
  sorry

theorem corrected_caterpillar_iid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (catProbability X Y g)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = trueTree := by
  sorry

theorem corrected_balanced_iid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (balProbability X Y g)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ s, (∀ t, empiricalCorrected G n ω s ≤ empiricalCorrected G n ω t) ↔
        s = rivalTree := by
  sorry

theorem weighted_eventually_prefers_rival
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Fin 15) (hG : Measurable (G 0))
    (hindep : Pairwise (fun i j => IndepFun (G i) (G j) μ))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hlaw : ∀ g, μ (G 0 ⁻¹' {g}) = ENNReal.ofReal (catProbability (9/10) (9/10) g))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      empiricalWeighted G a b n ω rivalTree < empiricalWeighted G a b n ω trueTree := by
  sorry

end NormalizedMDCChallenge
