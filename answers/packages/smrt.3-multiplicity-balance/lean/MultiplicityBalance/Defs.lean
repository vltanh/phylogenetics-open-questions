import Mathlib

set_option autoImplicit false

noncomputable section

namespace MultiplicityBalance

open scoped BigOperators

structure Weights (L : Type*) [Fintype L] where
  value : L → ℝ
  nonneg : ∀ l, 0 ≤ value l
  total : ∑ l, value l = 1

def mean {L : Type*} [Fintype L] (p : Weights L) (x : L → ℝ) : ℝ :=
  ∑ l, p.value l * x l

/-- Positive-part total variation; normalized weights make this half the L1 distance. -/
def imbalance {L : Type*} [Fintype L] (p q : Weights L) : ℝ :=
  ∑ l, max (p.value l - q.value l) 0

def extremalLevel {L : Type*} [Fintype L] (p q : Weights L)
    (lo hi : ℝ) (l : L) : ℝ :=
  if q.value l < p.value l then hi else lo

def rateChoice {L : Type*} [Fintype L] (p q : Weights L) (l : L) : Bool :=
  decide (q.value l < p.value l)

def rate (b : Bool) : ℝ := if b then 2 else 1

/-- Pairwise mismatch at common terminal age log 2, coalescence rate 1. -/
def baseMismatch (b : Bool) : ℝ := if b then 11 / 24 else 3 / 8

def baseCorrelation (b : Bool) : ℝ := if b then 1 / 12 else 1 / 4

def crossMismatch (b : Bool) (f : ℝ) : ℝ :=
  baseMismatch b + baseCorrelation b / 2 * (1 - Real.exp (-rate b * f))

/-- Standard pairwise MSC+CFN formula with coalescence rate one and decay h. -/
def mscMismatch (h t : ℝ) : ℝ :=
  (1 - Real.exp (-h * t) / (1 + h)) / 2

def UniversallyPreserves {L : Type*} [Fintype L] (p q : Weights L) : Prop :=
  ∀ (b : L → Bool) (f : ℝ), 0 < f →
    mean p (fun l => baseMismatch (b l)) <
      mean q (fun l => crossMismatch (b l) f)

def pairMass {S L : Type*} (counts : S → L → ℝ) (lengths : L → ℝ)
    (a b : S) (l : L) : ℝ := lengths l * counts a l * counts b l

def pairTotal {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) (a b : S) : ℝ := ∑ l, pairMass counts lengths a b l

def pairProfile {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) (a b : S) (l : L) : ℝ :=
  pairMass counts lengths a b l / pairTotal counts lengths a b

def pairWeights {S L : Type*} [Fintype L] [Nonempty L]
    (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l)
    (a b : S) : Weights L := by
  have hZ : 0 < pairTotal counts lengths a b :=
    Finset.sum_pos (fun l _ => mul_pos (mul_pos (hk l) (hc a l)) (hc b l))
      Finset.univ_nonempty
  exact {
    value := pairProfile counts lengths a b
    nonneg := fun l => (div_pos
      (mul_pos (mul_pos (hk l) (hc a l)) (hc b l)) hZ).le
    total := by
      simp only [pairProfile, ← Finset.sum_div]
      exact div_self hZ.ne'
  }

def BalancedCounts {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    pairProfile counts lengths a b = pairProfile counts lengths a c

def RankOneCounts {S L : Type*} (counts : S → L → ℝ) : Prop :=
  ∀ a b l t, counts a l * counts b t = counts a t * counts b l

def SeparableCounts {S L : Type*} (counts : S → L → ℝ) : Prop :=
  ∃ u : S → ℝ, ∃ v : L → ℝ,
    (∀ a, 0 < u a) ∧ (∀ l, 0 < v l) ∧ ∀ a l, counts a l = u a * v l

def alleleCount {I A : Type*} [Fintype I] [DecidableEq A]
    (sample : I → A) (a : A) : ℝ := ∑ i, if sample i = a then 1 else 0

def tensorCount {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] (x : I → A) (y : J → A) (z : K → A) (a b c : A) : ℝ :=
  alleleCount x a * alleleCount y b * alleleCount z c

def literalScore {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    (x : I → A) (y : J → A) (z : K → A) (score : A → A → A → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, score (x i) (y j) (z k)

def contractedScore {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [DecidableEq A] (x : I → A) (y : J → A) (z : K → A)
    (score : A → A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, tensorCount x y z a b c * score a b c

/-- The four complementary-pattern orbit probabilities of a clock-CFN triple. -/
def clockOrbit (A B C : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then A else if i = 1 then B else C

def correlationOrbit (x y : ℝ) : Fin 4 → ℝ :=
  clockOrbit ((1 + x + 2 * y) / 4) ((1 + x - 2 * y) / 4) ((1 - x) / 4)

def finiteLogScore {I : Type*} [Fintype I] (p q : I → ℝ) : ℝ :=
  ∑ i, p i * Real.log (q i)

def orbitLogScore (a b c d A B C : ℝ) : ℝ :=
  a * Real.log A + b * Real.log B + (c + d) * Real.log C

def cfnTransition (r : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + r) / 2 else (1 - r) / 2

/-- Literal rooted pruning with edge fidelities b,a,a,a*b. The last product
is precisely the clock condition on root-to-tip fidelities. -/
def clockPattern (a b : ℝ) (x y z : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Bool, ∑ v : Bool,
    cfnTransition b r v * cfnTransition a v x * cfnTransition a v y *
      cfnTransition (a * b) r z

/-- Exact three-bin pool-adjacent-violators fit; orbit counts sum to one.
Each output is A,B,C,C, with multiplicities 1,1,2. -/
def clockFit (a b c d : ℝ) : Fin 4 → ℝ :=
  if b ≤ a then
    if (c + d) / 2 ≤ b then clockOrbit a b ((c + d) / 2)
    else if (b + c + d) / 3 ≤ a then
      clockOrbit a ((b + c + d) / 3) ((b + c + d) / 3)
    else clockOrbit (1 / 4) (1 / 4) (1 / 4)
  else if (c + d) / 2 ≤ (a + b) / 2 then
    clockOrbit ((a + b) / 2) ((a + b) / 2) ((c + d) / 2)
  else clockOrbit (1 / 4) (1 / 4) (1 / 4)

def MLGood (a b c d : ℝ) : Prop :=
  b < a ∧ c < b ∧ d < b ∧ 0 < c ∧ 0 < d

def orbitTest (a b c d : ℝ) (j : Fin 5) : ℝ :=
  if j = 0 then a - b else if j = 1 then b - c else if j = 2 then b - d
  else if j = 3 then c else d

end MultiplicityBalance
