module
public import Mathlib
public noncomputable section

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
open BetaFringes Filter Topology
open scoped BigOperators

theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  sorry

theorem conditionalBinomial (q : Rule) (hq : proper q) (n m k : ℕ) (hn : 0<n) (hk : k ≤ m) :
    prob q n (fun t => mCount 4 t=m ∧ balancedFour t=k) =
    prob q n (fun t => mCount 4 t=m) * (m.choose k : ℝ)*(q 4 2)^k*(1-q 4 2)^(m-k) := by
  sorry

theorem abundance (q : Rule) (hq : proper q) (hm : moderate q) (k : ℕ) (hk : 2 ≤ k) :
    linearOften q k ∧ ∀ t, k * mCount k t ≤ leaves t := by
  sorry

theorem allBeta (b : ℝ) (hb : -2 < b) :
    proper (qBeta b) ∧ moderate (qBeta b) := by
  sorry

theorem consistent (b : ℝ) (hb : -2 < b) (eps : ℝ) (he : 0 < eps) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t => eps < |estimate t-b|))
      Filter.atTop (nhds 0) := by
  sorry

theorem gaussian (b : ℝ) (hb : -2 < b) (x : ℝ) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t =>
      Real.sqrt (mCount 4 t) * (estimate t-b) / sigma b ≤ x)) Filter.atTop (nhds (gaussCDF x)) := by
  sorry

theorem subFamilyBalance (lam eta : ℝ) (hl : 0≤lam) (he : 0≤eta) (hu : eta<1) :
    Balance (J lam eta) := by
  sorry

theorem finiteMean (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    ev q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i * conditionalMean q lam eta s i := by
  sorry

theorem finiteVariance (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    variance q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i *
    (variance q i (J lam eta) + variance q (s-i) (J lam eta) +
    (conditionalMean q lam eta s i - ev q s (J lam eta))^2) := by
  sorry

theorem confidenceTransfer (b eps : ℝ) (hb : -2 < b) (hn : 0≤eps) (n : ℕ) (nPos : 0<n)
    (accept : ℕ → ℕ → ℝ → Prop) [∀ m j x, Decidable (accept m j x)]
    (h : ∀ m : ℕ, 1-eps ≤ ∑ j ∈ (Finset.range (m+1)).filter (fun j => accept m j (p b)),
      (m.choose j : ℝ)*(p b)^j*(1-p b)^(m-j)) :
    1-eps ≤ prob (qBeta b) n (fun t => accept (mCount 4 t) (balancedFour t) (p b)) := by
  sorry
end BetaFringesChallenge
