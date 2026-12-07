module

public import Mathlib

/-! Exact rooted-forest transitions under independent lineage inheritance.
The shared block is copied verbatim to the independent Palomar Challenge. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TwoCycleChains
noncomputable section
open scoped BigOperators

abbrev Kernel (n : ℕ) := Fin n → Fin n → ℝ

def mulK {n : ℕ} (P Q : Kernel n) : Kernel n :=
  fun i j => ∑ k, P i k * Q k j

/-- States: three singletons; the three possible single mergers;
then the three possible completed rooted triples, remembering the first merger. -/
def kernel3 (a b : ℝ) : Kernel 7 := fun i j =>
  match i.val, j.val with
  | 0, 0 => b
  | 0, 1 | 0, 2 | 0, 3 => (a-b)/2
  | 0, 4 | 0, 5 | 0, 6 => (2-3*a+b)/6
  | 1, 1 | 2, 2 | 3, 3 => a
  | 1, 4 | 2, 5 | 3, 6 => 1-a
  | 4, 4 | 5, 5 | 6, 6 => 1
  | _, _ => 0

def edge3 (x : ℝ) : Kernel 7 := kernel3 x (x^3)

def survive2 (g x y : ℝ) : ℝ :=
  g^2*x + (1-g)^2*y + 2*g*(1-g)

def survive3 (g x y : ℝ) : ℝ :=
  g^3*x^3 + (1-g)^3*y^3 + 3*g^2*(1-g)*x + 3*g*(1-g)^2*y

/-- A specified pair merges, the third lineage remains separate. The first two
terms route all three lineages together; the last two route the pair separately. -/
def routedPair (g x y : ℝ) : ℝ :=
  g^3*x*(1-x)*(1+x)/2 + (1-g)^3*y*(1-y)*(1+y)/2 +
  g^2*(1-g)*(1-x) + g*(1-g)^2*(1-y)

/-- A specified rooted triple completes inside one of the two parental edges. -/
def routedTriple (g x y : ℝ) : ℝ :=
  g^3*(1-x)^2*(x+2)/6 + (1-g)^3*(1-y)^2*(y+2)/6

/-- Sum over the eight independent parental assignments, retaining rooted history. -/
def cycle3 (g x y : ℝ) : Kernel 7 := fun i j =>
  match i.val, j.val with
  | 0, 0 => survive3 g x y
  | 0, 1 | 0, 2 | 0, 3 => routedPair g x y
  | 0, 4 | 0, 5 | 0, 6 => routedTriple g x y
  | 1, 1 | 2, 2 | 3, 3 => survive2 g x y
  | 1, 4 | 2, 5 | 3, 6 => g^2*(1-x)+(1-g)^2*(1-y)
  | 4, 4 | 5, 5 | 6, 6 => 1
  | _, _ => 0

def chain3 : List (ℝ × ℝ) → Kernel 7
  | [] => kernel3 1 1
  | p :: ps => mulK (kernel3 p.1 p.2) (chain3 ps)

def totalA (ps : List (ℝ × ℝ)) : ℝ := (ps.map Prod.fst).prod
def totalB (ps : List (ℝ × ℝ)) : ℝ := (ps.map Prod.snd).prod

/-- Arbitrary input distribution and arbitrary finite continuation, including
relabeling, attachment to other lineages, and forgetting roots. -/
def contextual {m : ℕ} (u : Fin 7 → ℝ) (P : Kernel 7)
    (v : Fin 7 → Fin m → ℝ) (o : Fin m) : ℝ :=
  ∑ i, ∑ j, u i * P i j * v j o

def mimicX (r : ℝ) : ℝ := (1+6*r^3)/(1+6*r^2)
def mimicY (r : ℝ) : ℝ := (1-6*r^3)/(1+6*r^2)
def mimicA (r : ℝ) : ℝ := (1+3*r^2)/(1+6*r^2)

def cancellationRoot : ℝ := Real.sqrt (53/156)
def cancellationX : ℝ := (1+cancellationRoot)/2
def cancellationY : ℝ := (1-cancellationRoot)/2

/-- Four-lineage shape states: four singles; one pair and two singles;
two pairs; a rooted triple and a singleton; completed balanced;
completed caterpillar. -/
def edgeRow4 (x : ℝ) : Fin 6 → ℝ := fun j =>
  match j.val with
  | 0 => x^6
  | 1 => 2*x^3-2*x^6
  | 2 => (9*x/5-3*x^3+6*x^6/5)/3
  | 3 => 2*(9*x/5-3*x^3+6*x^6/5)/3
  | 4 => (1-9*x/5+x^3-x^6/5)/3
  | _ => 2*(1-9*x/5+x^3-x^6/5)/3

/-- Below a three-plus-one parental assignment, only the triple can coalesce. -/
def split31 (x : ℝ) : Fin 6 → ℝ := fun j =>
  match j.val with
  | 0 => x^3
  | 1 => 3*(x-x^3)/2
  | 3 => 1-3*x/2+x^3/2
  | _ => 0

/-- Below a two-plus-two assignment, the two pairs coalesce independently. -/
def split22 (x y : ℝ) : Fin 6 → ℝ := fun j =>
  match j.val with
  | 0 => x*y
  | 1 => (1-x)*y+x*(1-y)
  | 2 => (1-x)*(1-y)
  | _ => 0

def lift4 (row : Fin 6 → ℝ) (a b : ℝ) : Kernel 6 := fun i j =>
  match i.val, j.val with
  | 0, _ => row j
  | 1, 1 => b
  | 1, 2 => (a-b)/2
  | 1, 3 => a-b
  | 1, 4 => (2-3*a+b)/6
  | 1, 5 => (2-3*a+b)/3
  | 2, 2 | 3, 3 => a
  | 2, 4 | 3, 5 => 1-a
  | 4, 4 | 5, 5 => 1
  | _, _ => 0

def edge4 (x : ℝ) : Kernel 6 := lift4 (edgeRow4 x) x (x^3)

/-- The sixteen parental assignments grouped by sizes 4+0,3+1,2+2. -/
def cycle4 (g x y : ℝ) : Kernel 6 :=
  lift4 (fun j => g^4*edgeRow4 x j+(1-g)^4*edgeRow4 y j+
    4*g^3*(1-g)*split31 x j+4*g*(1-g)^3*split31 y j+
    6*g^2*(1-g)^2*split22 x y j)
    (survive2 g x y) (survive3 g x y)

/-- After the fifth lineage joins, probability that it is the middle leaf
of the unrooted quintet, for each of the six forest-shape states. -/
def middleWeight : Fin 6 → ℝ := fun i =>
  match i.val with
  | 0 => 1/5
  | 1 => 1/3
  | 2 | 4 => 1
  | _ => 0

def quintetScore (P : Kernel 6) : ℝ := ∑ j, P 0 j * middleWeight j

def firstCycle : Kernel 6 := cycle4 (1/2) (1/2) (1/2)
def secondCycle : Kernel 6 := cycle4 (1/2) (1/4) (3/4)
def orderCD : Kernel 6 :=
  mulK (mulK (mulK firstCycle (edge4 (1/2))) secondCycle) (edge4 (1/2))
def orderDC : Kernel 6 :=
  mulK (mulK (mulK secondCycle (edge4 (1/2))) firstCycle) (edge4 (1/2))

/-- Four-clade (((A,B),C),D), with all three internal edge probabilities 1/2. -/
def noMergeBelow : ℝ := (1/2)^1*(1/2)^3*(1/2)^6

/-- Common contribution from entries with fewer than four lineages is arbitrary. -/
def fullScore (common : ℝ) (P : Kernel 6) : ℝ :=
  common + noMergeBelow * quintetScore P

/-- Exact positive stochastic image of one half-inheritance 2-cycle. -/
def halfS (a : ℝ) : ℝ := 4*a-2
def halfD (a b : ℝ) : ℝ := 32*b-(halfS a)^3-12*halfS a

def HalfFeasible (a b : ℝ) : Prop :=
  0 < halfS a ∧ halfS a < 2 ∧ 0 ≤ halfD a b ∧
  halfD a b < 3*(halfS a)^3 ∧ halfD a b < 3*halfS a*(2-halfS a)^2

def HalfInterior (a b : ℝ) : Prop :=
  0 < halfS a ∧ halfS a < 2 ∧ 0 < halfD a b ∧
  halfD a b < 3*(halfS a)^3 ∧ halfD a b < 3*halfS a*(2-halfS a)^2

def halfX (a b : ℝ) : ℝ :=
  (halfS a + Real.sqrt (halfD a b/(3*halfS a)))/2
def halfY (a b : ℝ) : ℝ :=
  (halfS a - Real.sqrt (halfD a b/(3*halfS a)))/2

abbrev TwoCycleInput := Fin 7 → ℝ

def positiveInput (p : TwoCycleInput) : Prop := ∀ i, 0 < p i ∧ p i < 1

def twoA (p : TwoCycleInput) : ℝ :=
  survive2 (p 0) (p 1) (p 2) * p 3 * survive2 (p 4) (p 5) (p 6)
def twoB (p : TwoCycleInput) : ℝ :=
  survive3 (p 0) (p 1) (p 2) * (p 3)^3 * survive3 (p 4) (p 5) (p 6)
def twoKernel (p : TwoCycleInput) : Kernel 7 :=
  mulK (mulK (cycle3 (p 0) (p 1) (p 2)) (edge3 (p 3)))
    (cycle3 (p 4) (p 5) (p 6))

def countWitness : TwoCycleInput :=
  ![1/2, 9/10, 7/10, 99/100, 1/2, 9/10, 7/10]

def collisionRegion : Set TwoCycleInput :=
  {p | positiveInput p ∧ HalfInterior (twoA p) (twoB p)}

/-- A finite, executable rooted-gene-tree model used to derive the quintet
observation weights without assuming them. Child ordering is immaterial. -/
inductive RTree where
  | tip : ℕ → RTree
  | join : RTree → RTree → RTree
  deriving DecidableEq, Repr

def geneLeaves : RTree → Finset ℕ
  | .tip i => {i}
  | .join l r => geneLeaves l ∪ geneLeaves r

/-- A two-leaf side of an internal unrooted split contains taxon 4 exactly
when a rooted clade has size two and contains 4, or size three and omits 4. -/
def hasOutsideCherry : RTree → Bool
  | .tip _ => false
  | .join l r =>
    let S := geneLeaves (.join l r)
    (decide (S.card=2 ∧ 4∈S) || decide (S.card=3 ∧ 4∉S)) ||
      hasOutsideCherry l || hasOutsideCherry r

def mergeForest (F : List RTree) (i j : ℕ) : List RTree :=
  ((F.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst) ++
    [.join (F.getD i (.tip 0)) (F.getD j (.tip 0))]

/-- Complete the forest by uniform binary mergers in one ancestral population.
Four mergers suffice for the five distinct tips used below. -/
def rootCompletion : ℕ → List RTree → ℚ
  | 0, F => if F.length=1 then
      (if hasOutsideCherry (F.getD 0 (.tip 0)) then 0 else 1) else 0
  | fuel+1, F => if F.length=1 then
      (if hasOutsideCherry (F.getD 0 (.tip 0)) then 0 else 1) else
      ((List.range F.length).map fun i =>
        ((List.range F.length).map fun j =>
          if i < j then rootCompletion fuel (mergeForest F i j) else 0).sum).sum /
        (F.length.choose 2 : ℚ)

def shapeForest (i : Fin 6) : List RTree :=
  match i.val with
  | 0 => [.tip 0, .tip 1, .tip 2, .tip 3]
  | 1 => [.join (.tip 0) (.tip 1), .tip 2, .tip 3]
  | 2 => [.join (.tip 0) (.tip 1), .join (.tip 2) (.tip 3)]
  | 3 => [.join (.join (.tip 0) (.tip 1)) (.tip 2), .tip 3]
  | 4 => [.join (.join (.tip 0) (.tip 1)) (.join (.tip 2) (.tip 3))]
  | _ => [.join (.join (.join (.tip 0) (.tip 1)) (.tip 2)) (.tip 3)]

def rootMiddleRat (i : Fin 6) : ℚ :=
  rootCompletion 4 (shapeForest i ++ [.tip 4])

def middleWeightRat (i : Fin 6) : ℚ :=
  match i.val with
  | 0 => 1/5
  | 1 => 1/3
  | 2 | 4 => 1
  | _ => 0

abbrev ManyInput (k : ℕ) := (Fin (k+1) → Fin 3 → ℝ) × (Fin k → ℝ)

def positiveMany {k : ℕ} (p : ManyInput k) : Prop :=
  (∀ i j, 0 < p.1 i j ∧ p.1 i j < 1) ∧
  (∀ i, 0 < p.2 i ∧ p.2 i < 1)

def manyA {k : ℕ} (p : ManyInput k) : ℝ :=
  (∏ i, survive2 (p.1 i 0) (p.1 i 1) (p.1 i 2)) * ∏ i, p.2 i

def manyB {k : ℕ} (p : ManyInput k) : ℝ :=
  (∏ i, survive3 (p.1 i 0) (p.1 i 1) (p.1 i 2)) * (∏ i, p.2 i)^3

/-- Commutation permits listing the cycle factors before their spacers. -/
def manyPairs {k : ℕ} (p : ManyInput k) : List (ℝ × ℝ) :=
  List.ofFn (fun i => (survive2 (p.1 i 0) (p.1 i 1) (p.1 i 2),
    survive3 (p.1 i 0) (p.1 i 1) (p.1 i 2))) ++
  List.ofFn (fun i => (p.2 i, (p.2 i)^3))

def manyKernel {k : ℕ} (p : ManyInput k) : Kernel 7 := chain3 (manyPairs p)

def manyRegion (k : ℕ) : Set (ManyInput k) :=
  {p | positiveMany p ∧ HalfInterior (manyA p) (manyB p)}

/-- At epsilon=0 the first cycle is an asymmetric positive tree mimic;
the other cycles and all spacers are identity transitions. Positive epsilon
moves every padded factor into the positive finite parameter domain. -/
def paddedMany (k : ℕ) (epsilon : ℝ) : ManyInput k :=
  (Fin.cases ![1/2, 131/155, 119/155]
    (fun _ => ![1/2, 1-epsilon, 1-epsilon]), fun _ => 1-epsilon)

end
end TwoCycleChains
-- END SHARED DEFINITIONS
