module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
namespace I2Moments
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

def toll (i j : ℕ) : ℝ := |(i : ℝ) - j| / (i+j-2 : ℕ)

def Tree.raw : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.raw + r.raw + toll l.size r.size

def Tree.index (t : Tree) : ℝ := t.raw / (t.size-2 : ℕ)
def m (M : Model) (n : ℕ) := average M n Tree.raw
def mean (M : Model) (n : ℕ) := average M n Tree.index
def variance (M : Model) (n : ℕ) :=
  average M n (fun t => (t.index-mean M n)^2)
def rootMean (M : Model) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * toll i (k-i)
def rootVariance (M : Model) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * (toll i (k-i)+m M i+m M (k-i)-m M k)^2
def cladeSum (M : Model) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, clades M n k * f k

def uncond (k : ℕ) : ℝ := (cath k : ℝ) / (2*4^k)
def alpha : Model → ℝ
  | .yule => 2*Real.log 2/3
  | .uniform => ∑' a : ℕ, ∑' b : ℕ, uncond a * uncond b * (|(a : ℝ)-b| / (a+b : ℕ))
def yuleSigmaSq : ℝ := ∑' k : ℕ, if 2≤k then 2*rootVariance .yule k/(k*(k+1) : ℕ) else 0

def normalCDF (x : ℝ) : ℝ := ∫ t in Set.Iic x, Real.exp (-t^2/2)/Real.sqrt (2*Real.pi)
def scaledCDF (M : Model) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact average M n (fun t => if Real.sqrt n * (t.index-alpha M)≤x then 1 else 0)
def error (M : Model) (n : ℕ) : ℝ := by
  classical
  exact average M n (fun t => if decide (t.index≤1/2) = decide (M = .yule) then 0 else 1)
end I2Moments
