module
public import Mathlib

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical BigOperators

abbrev Labels := Finset ℕ
abbrev Hierarchy := Finset Labels
abbrev Word := List (Option ℕ)
abbrev Law := Labels → Hierarchy → ℝ

def fork (x y : Labels) (a b : Hierarchy) : Hierarchy :=
  insert (x ∪ y) (a ∪ b)

/-- All vertex descendant sets, including root and singletons, encode an unordered rooted tree. -/
inductive Binary : Labels → Hierarchy → Prop where
  | leaf (i : ℕ) : Binary {i} {{i}}
  | node {x y : Labels} {a b : Hierarchy} :
      Binary x a → Binary y b → Disjoint x y → Binary (x ∪ y) (fork x y a b)

def restrictTree (h : Hierarchy) (s : Labels) : Hierarchy :=
  (h.image fun u => u ∩ s).filter Finset.Nonempty

def comb (xs : List ℕ) : Hierarchy :=
  (xs.toFinset.image fun x => ({x} : Labels)) ∪
    ((Finset.Icc 2 xs.length).image fun k => (xs.take k).toFinset)

def histories (x : Labels) : List Word :=
  (none :: (x.sort (· ≤ ·)).map some).permutations

def tree (w : Word) : Hierarchy :=
  let left := (w.takeWhile Option.isSome).filterMap id
  let right := (((w.dropWhile Option.isSome).drop 1).filterMap id).reverse
  fork left.toFinset right.toFinset (comb left) (comb right)

/-- Marked word with both sides specified in bottom-first order. -/
def markedWord (left right : List ℕ) : Word :=
  (left.map some) ++ [none] ++ right.reverse.map some

/-- The hierarchy of a root join of the given bottom-first arms. -/
def arms (left right : List ℕ) : Hierarchy :=
  fork left.toFinset right.toFinset (comb left) (comb right)

def eraseTo (w : Word) (s : Labels) : Word :=
  w.filter fun a => match a with
    | none => true
    | some i => decide (i ∈ s)

def eventCount {α : Type} (xs : List α) (event : α → Prop) [DecidablePred event] : ℕ :=
  (xs.filter fun a => decide (event a)).length

def uniformMass {α : Type} (xs : List α) (event : α → Prop) [DecidablePred event] : ℝ :=
  (eventCount xs event : ℝ) / xs.length

def markedLaw (x : Labels) (h : Hierarchy) : ℝ :=
  uniformMass (histories x) (fun w => tree w = h)

def combLaw (x : Labels) (h : Hierarchy) : ℝ :=
  uniformMass (x.sort (· ≤ ·)).permutations (fun w => comb w = h)

def pdaLaw (x : Labels) (h : Hierarchy) : ℝ := by
  classical
  exact if Binary x h then
    1 / ((Finset.range (x.card - 1)).prod fun i => (2*i+1 : ℝ)) else 0

def yuleLaw (x : Labels) (h : Hierarchy) : ℝ := by
  classical
  exact if Binary x h then
    (2 : ℝ)^(x.card-1) /
      (x.card.factorial * ((h.filter fun u => 1 < u.card).prod fun u => (u.card-1 : ℕ)) : ℕ)
    else 0

/-- Finite mass of an event, summing over possible cluster families on x. -/
def mass (p : Law) (x : Labels) (event : Hierarchy → Prop) : ℝ := by
  classical
  exact ∑ h ∈ x.powerset.powerset, if event h then p x h else 0

def ProbabilityLaw (p : Law) : Prop :=
  ∀ x, x.Nonempty → (∀ h, 0 ≤ p x h) ∧
    (∀ h, ¬ Binary x h → p x h = 0) ∧ mass p x (fun _ => True) = 1

def Exchangeable (p : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h (σ : Equiv.Perm ℕ),
    p (x.image σ) (h.image fun u => u.image σ) = p x h

def SamplingConsistent (p : Law) : Prop :=
  ∀ x s, s.Nonempty → s ⊆ x → ∀ t,
    mass p x (fun h => restrictTree h s = t) = p s t

/-- Factored joint mass plus positive conditioning probability. -/
def Eliminate (p : Law) (x c : Labels) : Prop :=
  0 < mass p x (fun h => c ∈ h) ∧ ∀ t,
    mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) =
      mass p x (fun h => c ∈ h) * p (x \ c) t

def AllElimination (p : Law) : Prop :=
  ∀ x c, c.Nonempty → c ⊂ x → Eliminate p x c

def PairElimination (p : Law) : Prop :=
  ∀ x c, c.card = 2 → c ⊂ x → Eliminate p x c

def BicombSupport (p : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h, p x h ≠ 0 → ∃ w ∈ histories x, tree w = h

def SameFamily (p q : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h, p x h = q x h

/-- Candidate deletion locations in a marked order with `s` survivors. -/
def placements (s c : ℕ) : Finset Labels :=
  (Finset.range (s + c + 1)).powersetCard c

def finalPositions (s c : ℕ) : Labels :=
  (Finset.range c).image (fun i => s + 1 + i)

/-- The location sets where the deleted labels occupy a whole end of the word. -/
def endPlacements (s c : ℕ) : Finset Labels :=
  {Finset.range c, finalPositions s c}

def quartetLabels : Labels := {0,1,2,3}
def fiveLabels : Labels := {0,1,2,3,4}
def balanced : Hierarchy := {{0}, {1}, {2}, {3}, {0,1}, {2,3}, quartetLabels}
def giraffe : Hierarchy := insert fiveLabels (insert {4} balanced)

/-- Root split weight. Each complementary pair contributes once in each orientation. -/
def rootProduct (x : Labels) (h : Hierarchy) : ℝ :=
  (∑ a ∈ h, if x \ a ∈ h then (a.card : ℝ) * (x \ a).card else 0) / 2

/-- The probability of a specified tree is a function of its root split sizes.
The arguments of w are the sizes less one. -/
def RootWeights (p : Law) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ {a b : Labels} {t u : Hierarchy}, Binary a t → Binary b u → Disjoint a b →
    p (a ∪ b) (fork a b t u) = w (a.card-1) (b.card-1)

def RootOnly (p : Law) : Prop := ∃ w, RootWeights p w

def FullSupport (p : Law) : Prop :=
  ∀ {x h}, Binary x h → 0 < p x h

/-- Probability proportional to the number of tip pairs separated by the root. -/
def productLaw (x : Labels) (h : Hierarchy) : ℝ :=
  if Binary x h then
    if x.card = 1 then 1 else 8 * rootProduct x h / (2^x.card * x.card.factorial)
  else 0

/-- Mass ratio for a specified interior, with s survivors and c inserted labels. -/
def productRate (s c : ℕ) : ℝ :=
  2*((s:ℝ)+2*c-1) * (2^s * s.factorial) / (2^(s+c) * (s+c).factorial)

/-- The odd double factorial (2n−1)!!, with empty product one. -/
def oddProd (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (2*i+1 : ℝ)

/-- Given the labelled root split, the child trees are independent draws
from the family on their respective label sets. -/
def MarkovBranching (p : Law) : Prop :=
  ∀ x c : Labels, c.Nonempty → c ⊂ x → ∀ t u : Hierarchy,
    mass p x (fun h => c ∈ h ∧ (x \ c) ∈ h ∧
      restrictTree h c = t ∧ restrictTree h (x \ c) = u) =
    mass p x (fun h => c ∈ h ∧ (x \ c) ∈ h) * p c t * p (x \ c) u

/-- Conditional on a labelled root split, each child has the law q for its labels,
independently of its sibling. The split weights v use actual leaf counts. -/
def HasChildren (p q : Law) (v : ℕ → ℕ → ℝ) : Prop :=
  ∀ {a b : Labels} {t u : Hierarchy}, Binary a t → Binary b u → Disjoint a b →
    p (a ∪ b) (fork a b t u) = v a.card b.card * q a t * q b u

/-- A common sampling-consistent family generates the independent child trees. -/
def CommonChildren (p : Law) : Prop :=
  ∃ q : Law, ProbabilityLaw q ∧ SamplingConsistent q ∧
    ∃ v, HasChildren p q v

/-- The root has two nonsingleton children. -/
def branching (x : Labels) (h : Hierarchy) : Prop :=
  ∃ a ∈ h, (x \ a) ∈ h ∧ 2 ≤ a.card ∧ 2 ≤ (x \ a).card

def expect (p : Law) (x : Labels) (f : Hierarchy → ℝ) : ℝ :=
  ∑ h ∈ x.powerset.powerset, p x h * f h

def bMass (p : Law) (x : Labels) : ℝ :=
  mass p x (branching x)

/-- A single observable on the complement of each prescribed cherry. -/
def RootPairTest (p : Law) (x : Labels) : Prop :=
  ∀ c ∈ x.powersetCard 2,
    mass p x (fun h => c ∈ h ∧ branching (x \ c) (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h) * bMass p (x \ c)

/-- The signed error in the test on the complementary root. -/
def rootError (p : Law) (x c : Labels) : ℝ :=
  mass p x (fun h => c ∈ h ∧ branching (x \ c) (restrictTree h (x \ c))) -
    mass p x (fun h => c ∈ h) * bMass p (x \ c)

/-- Bottom-first orders of the labels of a comb. -/
def orders (x : Labels) := (x.sort (· ≤ ·)).permutations

/-- Allocate labels to the two arms, retaining their relative orders within each arm. -/
def allocate (a : Labels) (l : List ℕ) : Hierarchy :=
  arms (l.filter fun i => decide (i ∈ a)) (l.filter fun i => decide (i ∉ a))

/-- Conditional law for a fixed allocation and a uniform order. -/
def allocatedLaw (a : Labels) : Law := fun x h =>
  uniformMass (orders x) (fun l => allocate a l = h)

/-- A fair independent choice of arm for every label. -/
def fairAllocation : Law := fun x h =>
  (∑ a ∈ x.powerset, allocatedLaw a x h) / 2 ^ x.card

/-- Choose fair allocation with probability 8/25 and an ordinary comb otherwise. -/
def sharpLaw : Law := fun x h =>
  (8/25) * fairAllocation x h + (17/25) * combLaw x h

/-- Agreement on all labelled trees of each indicated size. -/
def SameThrough (p q : Law) (N : ℕ) : Prop :=
  ∀ x : Labels, x.Nonempty → x.card ≤ N → ∀ h, p x h = q x h

/-- Pair deletion on an initial range of sample sizes. -/
def PairsThrough (p : Law) (n : ℕ) : Prop :=
  ∀ x c : Labels, x.card ≤ n → c.card = 2 → c ⊂ x → Eliminate p x c

def GroupsThrough (p : Law) (n : ℕ) : Prop :=
  ∀ x c : Labels, x.card ≤ n → c.Nonempty → c ⊂ x → Eliminate p x c

/-- The possible parent laws when the child trees have a common consistent law. -/
def Canonical (p : Law) : Prop :=
  SameFamily p combLaw ∨ SameFamily p markedLaw ∨ SameFamily p pdaLaw ∨
    SameFamily p productLaw ∨ SameFamily p yuleLaw

/-- The component is chosen for the entire tree, with probabilities independent of sample size. -/
def mixture (a b d e f : ℝ) : Law :=
  fun x t => a * combLaw x t + b * markedLaw x t + d * pdaLaw x t +
    e * productLaw x t + f * yuleLaw x t

/-- Elimination tests restricted to nonempty groups of even cardinality. -/
def EvenElimination (p : Law) : Prop :=
  ∀ x c : Labels, c.Nonempty → Even c.card → c ⊂ x → Eliminate p x c

/-- The number of two-leaf clades. -/
def cherries (h : Hierarchy) : ℕ := (h.filter fun a => a.card = 2).card

def meanCherries (p : Law) (x : Labels) : ℝ :=
  expect p x (fun h => (cherries h : ℝ))

/-- Probability of at most k cherries. -/
def belowMass (p : Law) (x : Labels) (k : ℕ) : ℝ :=
  mass p x (fun h => cherries h ≤ k)

/-- Probability of at least k cherries. -/
def tailMass (p : Law) (x : Labels) (k : ℕ) : ℝ :=
  mass p x (fun h => k ≤ cherries h)

/-- A uniform upper bound on the expected number of cherries. -/
def BoundedMean (p : Law) : Prop := ∃ b : ℝ, ∀ x : Labels, x.Nonempty → meanCherries p x ≤ b

end Bicomb

namespace BicombChallenge

open Bicomb

theorem product_counterexample :
    ProbabilityLaw productLaw ∧ Exchangeable productLaw ∧ SamplingConsistent productLaw ∧
    AllElimination productLaw ∧ FullSupport productLaw ∧ ¬ MarkovBranching productLaw ∧
    ¬ SameFamily productLaw combLaw ∧ ¬ SameFamily productLaw pdaLaw ∧
    ¬ SameFamily productLaw yuleLaw ∧ ¬ SameFamily productLaw markedLaw := by
  sorry

theorem product_clade {x c : Labels} (hc : c.Nonempty) (hcx : c ⊂ x) :
    mass productLaw x (fun h => c ∈ h) =
      oddProd (c.card-1) * productRate (x \ c).card c.card ∧
    Eliminate productLaw x c := by
  sorry

theorem product_clade_trees {x c : Labels} (hc : c.Nonempty) (hcx : c ⊂ x) (g t : Hierarchy) :
    mass productLaw x (fun h => c ∈ h ∧ restrictTree h c = g ∧ restrictTree h (x \ c) = t) =
      mass productLaw x (fun h => c ∈ h) * pdaLaw c g * productLaw (x \ c) t := by
  sorry

theorem pda_selection (x : Labels) (hx : 2 ≤ x.card) :
    let z := (2 : ℝ)^(x.card-2) * (x.card-2).factorial / oddProd (x.card-1)
    expect pdaLaw x (fun h => rootProduct x h / (x.card.choose 2 : ℝ)) = z ∧
    ∀ h, pdaLaw x h * (rootProduct x h / (x.card.choose 2 : ℝ)) = z * productLaw x h := by
  sorry

theorem marked_counterexample :
    ProbabilityLaw markedLaw ∧ Exchangeable markedLaw ∧ SamplingConsistent markedLaw ∧
      AllElimination markedLaw ∧ BicombSupport markedLaw ∧
      ¬ SameFamily markedLaw combLaw ∧ ¬ SameFamily markedLaw pdaLaw ∧
      ¬ SameFamily markedLaw yuleLaw := by
  sorry

theorem marked_not_markov : ¬ MarkovBranching markedLaw := by
  sorry

theorem marked_given_order {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    {v : Word} (hv : v ∈ histories (x \ c)) :
    0 < uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) ∧
    uniformMass (histories x) (fun w => c ∈ tree w ∧ eraseTo w (x \ c) = v) /
      uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) =
      2 / ((x.card + 1).choose c.card : ℝ) := by
  sorry

theorem marked_clade_trees {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x) (t u : Hierarchy) :
    mass markedLaw x (fun h => c ∈ h ∧ restrictTree h c = t ∧ restrictTree h (x \ c) = u) =
      2 / ((x.card + 1).choose c.card : ℝ) * combLaw c t * markedLaw (x \ c) u := by
  sorry

theorem all_sampling {p : Law} (hp : ProbabilityLaw p) (hg : AllElimination p) : SamplingConsistent p := by
  sorry

theorem clade_positive {p : Law} {x c : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : c.Nonempty) (hsub : c ⊆ x) :
    0 < mass p x (fun h => c ∈ h) := by
  sorry

theorem root_prefix {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (n : ℕ) (hn : 7 ≤ n) (ht : PairsThrough p n) :
    SameThrough p pdaLaw n ∨ SameThrough p productLaw n := by
  sorry

theorem root_classification {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) :
    PairElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw := by
  sorry

theorem root_group_iff {p : Law} (hp : ProbabilityLaw p) (hr : RootOnly p) :
    AllElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw := by
  sorry

theorem root_sharp_threshold :
    ∃ p, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧
      FullSupport p ∧ RootOnly p ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate p x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊂ x → ¬ Eliminate p x c) := by
  sorry

theorem support_iff_giraffe_zero {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) : BicombSupport p ↔ p fiveLabels giraffe = 0 := by
  sorry

theorem bicomb_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (N : ℕ) (hn : 7 ≤ N)
    (ht : ∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) :
    SameThrough p combLaw N ∨ SameThrough p markedLaw N := by
  sorry

theorem bicomb_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    (∀ n, 6 ≤ n → RootPairTest p (Finset.range n)) ↔
      SameFamily p combLaw ∨ SameFamily p markedLaw := by
  sorry

theorem bicomb_pair_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  sorry

theorem bicomb_stability {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (ε : ℝ)
    (h₆ : |15 * rootError p (Finset.range 6) (Finset.range 2)| ≤ ε)
    (h₇ : |21 * rootError p (Finset.range 7) (Finset.range 2)| ≤ ε) :
    min (bMass p (Finset.range 4)) |bMass p (Finset.range 4) - 1/5| ≤ 9 * ε := by
  sorry

theorem sharp_threshold :
    ProbabilityLaw sharpLaw ∧ Exchangeable sharpLaw ∧ SamplingConsistent sharpLaw ∧
      BicombSupport sharpLaw ∧ bMass sharpLaw (Finset.range 4) = 3/25 ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate sharpLaw x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊆ x → ¬ Eliminate sharpLaw x c) := by
  sorry

theorem markov_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) (ht : PairsThrough p N) :
    SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨ SameThrough p yuleLaw N := by
  sorry

theorem markov_prefix_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) : PairsThrough p N ↔ GroupsThrough p N := by
  sorry

theorem markov_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw := by
  sorry

theorem markov_group_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hm : MarkovBranching p) :
    AllElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw := by
  sorry

theorem markov_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ MarkovBranching p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 := by
  sorry

theorem root_determination {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (N : ℕ) (hn : 7 ≤ N) :
    PairsThrough p N ↔ SameThrough p pdaLaw N ∨ SameThrough p productLaw N := by
  sorry

theorem bicomb_determination {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : p fiveLabels giraffe = 0)
    (N : ℕ) (hn : 7 ≤ N) :
    (∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) ↔
      SameThrough p combLaw N ∨ SameThrough p markedLaw N := by
  sorry

theorem markov_determination {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨
      SameThrough p yuleLaw N := by
  sorry

theorem child_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p markedLaw N ∨
      SameThrough p pdaLaw N ∨ SameThrough p productLaw N ∨ SameThrough p yuleLaw N := by
  sorry

theorem child_tests_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ GroupsThrough p N := by
  sorry

theorem child_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ CommonChildren p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 := by
  sorry

theorem child_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) :
    PairElimination p ↔ Canonical p := by
  sorry

theorem child_group_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p) :
    CommonChildren p ∧ AllElimination p ↔ Canonical p := by
  sorry

theorem mixture_rigid {a b d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) (h : PairsThrough (mixture a b d e f) 7) :
    a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  sorry

theorem mixture_iff {a b d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    AllElimination (mixture a b d e f) ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  sorry

theorem mixture_determination {a b d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    PairsThrough (mixture a b d e f) 7 ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  sorry

theorem mixture_through_six {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d=1) :
    GroupsThrough (mixture 0 b d 0 0) 6 := by
  sorry

theorem even_prefix_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) :
    GroupsThrough p N ↔
      ∀ x c : Labels, x.card ≤ N → c.Nonempty → Even c.card → c ⊂ x → Eliminate p x c := by
  sorry

theorem all_iff_even {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p) :
    AllElimination p ↔ EvenElimination p := by
  sorry

theorem pair_prefix_triple {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) (hg : PairsThrough p N) (x c : Labels)
    (hx : x.card ≤ N)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c := by
  sorry

theorem pair_implies_triple {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (x c : Labels)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c := by
  sorry

theorem yule_perturbation (n : ℕ) (hn : 0 < n) (r : Law) (he : Exchangeable r)
    (hb : ∀ x : Labels, x.card = n → ∀ t, ¬ Binary x t → r x t = 0)
    (hz : ∀ x : Labels, x.card = n → mass r x (fun _ => True) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → ∃ p : Law,
      ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
        ∀ x : Labels, x.card = n → ∀ t, p x t = yuleLaw x t + z * r x t := by
  sorry

theorem early_pairs_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (n : ℕ) (hn : n ≤ 7) :
    PairsThrough p n ↔ GroupsThrough p n := by
  sorry

theorem finite_pair_separation :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
      SameThrough p yuleLaw 7 ∧ PairsThrough p 8 ∧
      (∃ x c : Labels, x.card = 8 ∧ c.card = 4 ∧ c ⊂ x ∧ ¬ Eliminate p x c) ∧
      ¬ GroupsThrough p 8 := by
  sorry

theorem split_factor {p : Law} {x a c : Labels} (hp : ProbabilityLaw p) (hg : AllElimination p)
    (hcx : c ⊂ x) (ha : a.Nonempty) (hac : a ⊂ c)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) * mass p (x \ c) f := by
  sorry

theorem support_growth {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) (x : Labels) (hx : x.Nonempty) :
    ∃ h, 0 < p x h ∧ x.card / 4 ≤ cherries h := by
  sorry

theorem upper_concentration {p : Law} {x : Labels} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a : ℕ} (ha : 0 < a) (j : ℕ)
    {θ : ℝ} (hθ : meanCherries p x ≤ θ * a) :
    tailMass p x (a+j) ≤ θ^j := by
  sorry

theorem lower_concentration {p : Law} {x : Labels} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a j : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : (a : ℝ) + j ≤ θ * meanCherries p x) :
    belowMass p x a ≤ θ^j := by
  sorry

theorem logarithmic_growth {p : Law} {x : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) {k : ℕ} (hk : 0 < k)
    (hn : D^(2*k) ≤ x.card) :
    k * (p fiveLabels giraffe / 4)^2 ≤ meanCherries p x := by
  sorry

theorem bounded_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : AllElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  sorry

theorem variance_bound {p : Law} {x y : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hy : y.Nonempty) (hn : 3 * y.card ≤ x.card) :
    expect p x (fun h => (cherries h : ℝ) ^ 2) - meanCherries p x ^ 2 ≤
      6 * (meanCherries p x - meanCherries p y) := by
  sorry

theorem pair_growth_step {p : Law} {x y : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) (hy : y.Nonempty) (hx : 8 ≤ x.card)
    (hm : 4 * (y.card:ℝ) ≤ x.card * p fiveLabels giraffe) :
    meanCherries p y + p fiveLabels giraffe / 28 ≤ meanCherries p x := by
  sorry

theorem pair_logarithmic {p : Law} {x : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) (k : ℕ) (hn : D^k ≤ x.card) :
    k * (p fiveLabels giraffe / 28) ≤ meanCherries p x := by
  sorry

theorem pair_bounded_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  sorry

theorem cherry_range {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (hgir : 0 < p fiveLabels giraffe)
    (x : Labels) (hx : 2 ≤ x.card) (k : ℕ) :
    (∃ h, 0 < p x h ∧ cherries h = k) ↔ 1 ≤ k ∧ 2*k ≤ x.card := by
  sorry

end BicombChallenge
