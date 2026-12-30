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
