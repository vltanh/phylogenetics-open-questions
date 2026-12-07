module
public import Mathlib
@[expose] public noncomputable section

namespace BetaFringes

inductive Tree where | leaf | fork (l r : Tree) deriving DecidableEq
def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r
def mCount (k : ℕ) : Tree → ℕ
  | .leaf => if k=1 then 1 else 0
  | .fork l r => mCount k l + mCount k r + if leaves l + leaves r = k then 1 else 0
def balancedFour : Tree → ℕ
  | .leaf => 0
  | .fork l r => balancedFour l + balancedFour r + if leaves l=2 ∧ leaves r=2 then 1 else 0
def sackin : Tree → ℕ
  | .leaf => 0
  | .fork l r => sackin l + sackin r + leaves l + leaves r
def comb : ℕ → Tree
  | 0 => .leaf
  | 1 => .leaf
  | k+2 => .fork .leaf (comb (k+1))
def isComb : Tree → Prop
  | .leaf => True
  | .fork l r => (l=.leaf ∧ isComb r) ∨ (r=.leaf ∧ isComb l)
def perfect : ℕ → Tree
  | 0 => .leaf
  | k+1 => .fork (perfect k) (perfect k)
def J (lam eta : ℝ) (t : Tree) := -(sackin t : ℝ)+lam*balancedFour t+eta*mCount 4 t
def Balance (f : Tree → ℝ) :=
  (∀ t, f (comb (leaves t)) ≤ f t ∧ (f (comb (leaves t))=f t ↔ isComb t)) ∧
  ∀ h t, leaves t=2^h → f t ≤ f (perfect h) ∧ (f t=f (perfect h) ↔ t=perfect h)

abbrev Rule := ℕ → ℕ → ℝ
def a (beta : ℝ) (i : ℕ) : ℝ := ∏ k ∈ Finset.range (i-1), ((k:ℝ)+beta+2)/(k+2)
def qBeta (beta : ℝ) (s i : ℕ) : ℝ :=
  a beta i*a beta (s-i)/(∑ j ∈ Finset.range (s-1), a beta (j+1)*a beta (s-j-1))
def proper (q : Rule) := ∀ s, 2 ≤ s →
  (∀ i, 0 < i → i < s → 0 < q s i) ∧ (∑ i ∈ Finset.range (s-1), q s (i+1))=1
def mid (q : Rule) (s : ℕ) : ℝ :=
  ∑ i ∈ (Finset.Icc 1 (s-1)).filter (fun i => s ≤ 3*i ∧ 3*i ≤ 2*s), q s i
def moderate (q : Rule) := ∃ c alpha : ℝ, 0 < c ∧ 0 ≤ alpha ∧ alpha < 1 ∧
  ∀ᶠ s : ℕ in Filter.atTop, c*(s:ℝ)^(-alpha) ≤ mid q s
def mass (q : Rule) : Tree → ℝ
  | .leaf => 1
  | .fork l r => q (leaves l + leaves r) (leaves l) * mass q l * mass q r
def pool : ℕ → Finset Tree
  | 0 => {.leaf}
  | d+1 => insert .leaf (((pool d).product (pool d)).image fun u => Tree.fork u.1 u.2)
def ev (q : Rule) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  ∑ t ∈ (pool n).filter (fun t => leaves t=n), mass q t * f t
def prob (q : Rule) (n : ℕ) (f : Tree → Prop) : ℝ := by
  classical
  exact ev q n fun t => if f t then 1 else 0
def variance (q : Rule) (n : ℕ) (f : Tree → ℝ) := ev q n (fun t => (f t-ev q n f)^2)
def linearOften (q : Rule) (k : ℕ) := ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
  ∀ᶠ n : ℕ in Filter.atTop, 1-eps ≤ prob q n (fun t => d*n ≤ (mCount k t:ℝ))
def p (b : ℝ) := (3*b+6)/(7*b+18)
def invP (x : ℝ) := (18*x-6)/(3-7*x)
def estimate (t : Tree) : ℝ :=
  let x := (balancedFour t : ℝ)/(mCount 4 t)
  if x < 3/7 then invP x else 0
def sigma (b : ℝ) := Real.sqrt (p b*(1-p b)*(7*b+18)^4/144)
def gaussCDF (x : ℝ) := ∫ t in Set.Iic x, Real.exp (-(t^2)/2) / Real.sqrt (2*Real.pi)
def conditionalMean (q : Rule) (lam eta : ℝ) (s i : ℕ) : ℝ :=
  ev q i (J lam eta) + ev q (s-i) (J lam eta) - s +
  (if i=2 ∧ s-i=2 then lam else 0) + (if s=4 then eta else 0)

end BetaFringes

namespace BetaFringesChallenge

open BetaFringes

/-- Complete clades of a fixed size use disjoint leaves. -/
theorem clade_count_bound (k : ℕ) (t : Tree) : k * mCount k t ≤ leaves t := by
  sorry

/-- Balanced four-leaf clades are included among the four-leaf clades. -/
theorem balanced_count_bound (t : Tree) : balancedFour t ≤ mCount 4 t := by
  sorry

/-- The probability of the balanced four-leaf tree under Aldous beta splitting. -/
theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  sorry

/-- The balanced-quartet probability lies in the estimator's inversion domain. -/
theorem probability_and_inverse (b : ℝ) (hb : -2 < b) :
    0 < p b ∧ p b < 3 / 7 ∧ invP (p b) = b := by
  sorry

/-- The split probabilities are positive and have total mass one at each size. -/
theorem proper_beta (b : ℝ) (hb : -2 < b) : proper (qBeta b) := by
  sorry

/-- Averaging conditional coverage bounds with the law of the trial count preserves coverage. -/
theorem coverage_average (sizes : Finset ℕ) (mass coverage : ℕ → ℝ) (c : ℝ)
    (hm : ∀ m ∈ sizes, 0 ≤ mass m) (ht : ∑ m ∈ sizes, mass m = 1)
    (hc : ∀ m ∈ sizes, c ≤ coverage m) :
    c ≤ ∑ m ∈ sizes, mass m * coverage m := by
  sorry

end BetaFringesChallenge
