module

public import Mathlib

@[expose] public section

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

end
end TwoCycleChains

namespace TwoCycleChains
noncomputable section
open scoped BigOperators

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

namespace TwoCycleChainsChallenge
open TwoCycleChains
open scoped BigOperators

/-- Lemma 1: exact independent-parent routing. Intentional independent challenge admission. -/
theorem cycle_reduction (g x y : ℝ) :
    cycle3 g x y = kernel3 (survive2 g x y) (survive3 g x y) := by
  sorry

/-- Lemma 1: stochastic nonnegativity. Intentional independent challenge admission. -/
theorem cycle_nonnegative {g x y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (i j : Fin 7) : 0 ≤ cycle3 g x y i j := by
  sorry

/-- Lemma 1: normalized routing. Intentional independent challenge admission. -/
theorem cycle_row_sum (g x y : ℝ) (i : Fin 7) :
    (∑ j, cycle3 g x y i j) = 1 := by
  sorry

/-- Lemma 1 and Theorem 4: strict survival interval. Intentional independent challenge admission. -/
theorem survive2_strict {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < survive2 g x y ∧ survive2 g x y < 1 := by
  sorry

/-- Theorem 2: exact rooted-history composition. Intentional independent challenge admission. -/
theorem kernel_multiplication (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = kernel3 (a*c) (b*d) := by
  sorry

/-- Theorem 2: arbitrary finite chains. Intentional independent challenge admission. -/
theorem chain_formula (ps : List (ℝ × ℝ)) :
    chain3 ps = kernel3 (totalA ps) (totalB ps) := by
  sorry

/-- Theorem 2: order independence. Intentional independent challenge admission. -/
theorem chain_permutation {ps qs : List (ℝ × ℝ)} (h : ps.Perm qs) :
    chain3 ps = chain3 qs := by
  sorry

/-- Theorem 2: complete kernel coordinates. Intentional independent challenge admission. -/
theorem kernel_coordinates (a b c d : ℝ) :
    kernel3 a b = kernel3 c d ↔ a=c ∧ b=d := by
  sorry

/-- Corollary 3: arbitrary finite surrounding context. Intentional independent challenge admission. -/
theorem contextual_equivalence {m : ℕ} {ps qs : List (ℝ × ℝ)}
    (ha : totalA ps = totalA qs) (hb : totalB ps = totalB qs)
    (u : Fin 7 → ℝ) (v : Fin 7 → Fin m → ℝ) (o : Fin m) :
    contextual u (chain3 ps) v o = contextual u (chain3 qs) v o := by
  sorry

/-- Theorem 4: exact ordinary-edge criterion. Intentional independent challenge admission. -/
theorem edge_equivalence (ps : List (ℝ × ℝ)) :
    chain3 ps = edge3 (totalA ps) ↔ totalB ps = (totalA ps)^3 := by
  sorry

/-- Theorem 5: strictly positive finite parameters. Intentional independent challenge admission. -/
theorem mimic_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1/2) :
    0 < mimicX r ∧ mimicX r < 1 ∧ 0 < mimicY r ∧ mimicY r < 1 ∧
      0 < mimicA r ∧ mimicA r < 1 := by
  sorry

/-- Theorem 5: explicit tree-mimicking family. Intentional independent challenge admission. -/
theorem mimic_coordinates (r : ℝ) :
    survive2 (1/2) (mimicX r) (mimicY r) = mimicA r ∧
    survive3 (1/2) (mimicX r) (mimicY r) = (mimicA r)^3 := by
  sorry

/-- Theorem 5: equality of complete rooted-history kernels. Intentional independent challenge admission. -/
theorem mimic_cycle (r : ℝ) :
    cycle3 (1/2) (mimicX r) (mimicY r) = edge3 (mimicA r) := by
  sorry

/-- Theorem 5: all lengths and positive spacers. Intentional independent challenge admission. -/
theorem edge_like_chain (as : List ℝ) :
    chain3 (as.map (fun a => (a, a^3))) = edge3 as.prod := by
  sorry

/-- Proposition 6: positivity of cancellation witness. Intentional independent challenge admission. -/
theorem cancellation_bounds :
    0 < cancellationX ∧ cancellationX < 1 ∧
      0 < cancellationY ∧ cancellationY < 1 := by
  sorry

/-- Proposition 6: exact cancellation coordinates. Intentional independent challenge admission. -/
theorem cancellation_coordinates :
    survive2 (1/2) (1/2) (1/2) = 3/4 ∧
    survive3 (1/2) (1/2) (1/2) = 13/32 ∧
    survive2 (1/2) cancellationX cancellationY = 3/4 ∧
    survive3 (1/2) cancellationX cancellationY = 729/1664 := by
  sorry

/-- Proposition 6: individually non-tree-like kernels. Intentional independent challenge admission. -/
theorem cancellation_identity :
    mulK (cycle3 (1/2) (1/2) (1/2))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9/16) ∧
    cycle3 (1/2) (1/2) (1/2) ≠ edge3 (3/4) ∧
    cycle3 (1/2) cancellationX cancellationY ≠ edge3 (3/4) := by
  sorry

/-- Proposition 6: positive-spacer cancellation. Intentional independent challenge admission. -/
theorem cancellation_with_spacer (z : ℝ) :
    mulK (mulK (cycle3 (1/2) (1/2) (1/2)) (edge3 z))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9*z/16) := by
  sorry

/-- Lemma 7: four-lineage edge normalization. Intentional independent challenge admission. -/
theorem edge4_row_sum (x : ℝ) (i : Fin 6) : (∑ j, edge4 x i j) = 1 := by
  sorry

/-- Lemma 7: grouped parental-assignment normalization. Intentional independent challenge admission. -/
theorem cycle4_row_sum (g x y : ℝ) (i : Fin 6) :
    (∑ j, cycle4 g x y i j) = 1 := by
  sorry

/-- Lemma 7: actual finite rooted-gene completion. Intentional independent challenge admission. -/
theorem root_middle_values (i : Fin 6) : rootMiddleRat i = middleWeightRat i := by
  sorry

/-- Lemma 7: unrooted quintet observation bridge. Intentional independent challenge admission. -/
theorem root_middle_real (i : Fin 6) : (rootMiddleRat i : ℝ) = middleWeight i := by
  sorry

/-- Theorem 8: exact four-lineage probabilities. Intentional independent challenge admission. -/
theorem sharp_conditional_values :
    quintetScore orderCD = 59050101889/171798691840 ∧
    quintetScore orderDC = 165103306627/515396075520 := by
  sorry

/-- Theorem 8: noncommutation gap. Intentional independent challenge admission. -/
theorem sharp_conditional_gap :
    quintetScore orderCD - quintetScore orderDC = 4705859/201326592 := by
  sorry

/-- Corollary 9: positive binary graft probability. Intentional independent challenge admission. -/
theorem no_merge_below_value : noMergeBelow = 1/1024 := by
  sorry

/-- Corollary 9: actual positive quintet difference. Intentional independent challenge admission. -/
theorem sharp_quintet_gap (common : ℝ) :
    fullScore common orderCD - fullScore common orderDC = 4705859/206158430208 := by
  sorry

/-- Corollary 9: distinct unrooted quintet distributions. Intentional independent challenge admission. -/
theorem sharp_quintet_distinction (common : ℝ) :
    fullScore common orderCD ≠ fullScore common orderDC := by
  sorry

/-- Theorem 10: necessary stochastic image conditions. Intentional independent challenge admission. -/
theorem half_image_forward {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) :
    HalfFeasible (survive2 (1/2) x y) (survive3 (1/2) x y) := by
  sorry

/-- Theorem 10: constructive positive inverse. Intentional independent challenge admission. -/
theorem half_image_inverse {a b : ℝ} (h : HalfFeasible a b) :
    0 < halfX a b ∧ halfX a b < 1 ∧ 0 < halfY a b ∧ halfY a b < 1 ∧
    survive2 (1/2) (halfX a b) (halfY a b) = a ∧
    survive3 (1/2) (halfX a b) (halfY a b) = b := by
  sorry

/-- Theorem 10: complete half-inheritance image. Intentional independent challenge admission. -/
theorem half_image_iff (a b : ℝ) :
    HalfFeasible a b ↔ ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      survive2 (1/2) x y=a ∧ survive3 (1/2) x y=b := by
  sorry

/-- Theorem 10: uniqueness up to parent exchange. Intentional independent challenge admission. -/
theorem half_image_unique {x y u v : ℝ} (hxy : x+y ≠ 0)
    (ha : survive2 (1/2) x y = survive2 (1/2) u v)
    (hb : survive3 (1/2) x y = survive3 (1/2) u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  sorry

/-- Corollary 11: certified one-cycle compression. Intentional independent challenge admission. -/
theorem single_cycle_compression (ps : List (ℝ × ℝ))
    (h : HalfFeasible (totalA ps) (totalB ps)) :
    chain3 ps = cycle3 (1/2) (halfX (totalA ps) (totalB ps))
      (halfY (totalA ps) (totalB ps)) := by
  sorry

/-- Theorem 12: the actual two-cycle and spacer kernel. Intentional independent challenge admission. -/
theorem two_kernel_coordinates (p : TwoCycleInput) :
    twoKernel p = kernel3 (twoA p) (twoB p) := by
  sorry

/-- Theorem 12: open set in all seven input parameters. Intentional independent challenge admission. -/
theorem collision_region_open : IsOpen collisionRegion := by
  sorry

/-- Theorem 12: exact positive witness. Intentional independent challenge admission. -/
theorem count_witness_coordinates :
    twoA countWitness = 8019/10000 ∧
    twoB countWitness = 130688602011/250000000000 := by
  sorry

/-- Theorem 12: nonempty interior. Intentional independent challenge admission. -/
theorem count_witness_interior : countWitness ∈ collisionRegion := by
  sorry

/-- Theorem 12: one-cycle representative throughout the open set. Intentional independent challenge admission. -/
theorem open_count_equivalence (p : TwoCycleInput) (h : p ∈ collisionRegion) :
    ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      twoKernel p = cycle3 (1/2) x y := by
  sorry

/-- Theorem 13: arbitrary positive cycle count coordinates. Intentional independent challenge admission. -/
theorem many_kernel_coordinates {k : ℕ} (p : ManyInput k) :
    manyKernel p = kernel3 (manyA p) (manyB p) := by
  sorry

/-- Theorem 13: open region in all 4n-1 parameters. Intentional independent challenge admission. -/
theorem many_region_open (k : ℕ) : IsOpen (manyRegion k) := by
  sorry

/-- Theorem 13: exact interior limiting kernel. Intentional independent challenge admission. -/
theorem padded_many_zero (k : ℕ) :
    manyA (paddedMany k 0) = 28/31 ∧
    manyB (paddedMany k 0) = (28/31)^3 := by
  sorry

/-- Theorem 13: strict stochastic image interior. Intentional independent challenge admission. -/
theorem padded_zero_interior (k : ℕ) :
    HalfInterior (manyA (paddedMany k 0)) (manyB (paddedMany k 0)) := by
  sorry

/-- Theorem 13: positive representative for every finite cycle count. Intentional independent challenge admission. -/
theorem many_region_nonempty (k : ℕ) : (manyRegion k).Nonempty := by
  sorry

/-- Theorem 13: one-cycle representative throughout every open region. Intentional independent challenge admission. -/
theorem arbitrary_count_equivalence {k : ℕ} (p : ManyInput k)
    (h : p ∈ manyRegion k) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      manyKernel p = cycle3 (1/2) x y := by
  sorry

end TwoCycleChainsChallenge
