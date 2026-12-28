module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
namespace CollessMoments
open scoped BigOperators
inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def branchWeight (M : Model) (s i : ℕ) : ℕ :=
  match M with
  | .uniform => 1
  | .yule => Nat.choose (s-2) (i-1)

def Tree.weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork l r => branchWeight M (l.size+r.size) l.size * l.weight M * r.weight M

def total (M : Model) (n : ℕ) : ℕ := ∑ t ∈ allTrees n, t.weight M
def average (M : Model) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  (∑ t ∈ allTrees n, (t.weight M : ℝ) * f t) / total M n
abbrev Toll := ℕ → ℕ → ℝ

def Tree.weightedSize (f : ℕ → ℝ) : Tree → ℝ
  | .leaf => f 0
  | .fork l r => f 2 + l.weightedSize f + r.weightedSize f

def childSize (f : ℕ → ℝ) (i : ℕ) : ℝ := (i : ℝ)*f 0+(i-1 : ℕ)*f 2

def splitToll (f : ℕ → ℝ) (D : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  D (childSize f i) (childSize f j)

def Tree.index (t : Toll) : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.index t + r.index t + t l.size r.size

def mean (M : Model) (t : Toll) (n : ℕ) := average M n (Tree.index t)
def variance (M : Model) (t : Toll) (n : ℕ) :=
  average M n (fun x => (x.index t - mean M t n)^2)

def cath (n : ℕ) := (2*n).choose n / (n+1)
def prob (M : Model) (n i : ℕ) : ℝ :=
  match M with
  | .yule => (1 : ℝ)/(n-1 : ℕ)
  | .uniform => (cath (i-1) : ℝ) * cath (n-i-1) / cath (n-1)

def phi (n : ℕ) : ℕ := ∏ j ∈ Finset.range (n-1), (2*j+1)

def clades (M : Model) (n k : ℕ) : ℝ :=
  match M with
  | .yule => if k=n then 1 else 2*(n : ℝ)/(k*(k+1) : ℕ)
  | .uniform => (n.choose k : ℝ)*phi k*phi (n-k+1)/phi n

def splitValue (M : Model) (t : Toll) (n i : ℕ) : ℝ :=
  t i (n-i) + mean M t i + mean M t (n-i)

def rootMean (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * t i (k-i)

def rootVariance (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * (splitValue M t k i - mean M t k)^2

def cladeSum (M : Model) (n : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, clades M n k * h k

/-- Restriction of a survey dissimilarity to lists of length two. -/
def Dissimilarity (D : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, D x y = D y x) ∧ (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y = 0 ↔ x=y)

def Symmetric (t : Toll) : Prop := ∀ i j, t i j = t j i
def Admissible (t : Toll) : Prop :=
  Symmetric t ∧ (∀ i, t i i = 0) ∧ (∀ i j, i ≠ j → 0 < t i j)

def addresses (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter
    fun x => x.1 < x.2 ∧ x.1+x.2 ≤ n

def determinesMean (M : Model) (n : ℕ) (q : Finset (ℕ × ℕ)) : Prop :=
  ∀ t u : Toll, Admissible t → Admissible u →
    (∀ x ∈ q, t x.1 x.2 = u x.1 x.2) → mean M t n = mean M u n

end CollessMoments
