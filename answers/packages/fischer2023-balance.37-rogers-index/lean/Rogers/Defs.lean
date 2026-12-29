module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
namespace Rogers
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

def cladeSum (M : Model) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, clades M n k * f k

def Tree.j : Tree → ℕ
  | .leaf => 0
  | .fork l r => l.j+r.j+(if l.size=r.size then 0 else 1)
def Tree.stairs (t : Tree) : ℝ := (t.j : ℝ)/(t.size-1 : ℕ)
def mean (M : Model) (n : ℕ) := average M n (fun t => (t.j : ℝ))
def variance (M : Model) (n : ℕ) := average M n (fun t => ((t.j : ℝ)-mean M n)^2)
def stairsMean (M : Model) (n : ℕ) := average M n Tree.stairs
def stairsVar (M : Model) (n : ℕ) := average M n (fun t => (t.stairs-stairsMean M n)^2)
abbrev Coeff := ℕ → ℝ
def conv (a b : Coeff) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), a i * b (n-i)
def evenLift (a : Coeff) (i : ℕ) : ℝ := if 2∣i then a (i/2) else 0
def c (i : ℕ) : ℝ := if i=0 then 0 else (((2*(i-1)).choose (i-1) : ℕ) : ℝ)/i
def lP (i : ℕ) : ℝ := ((2*i).choose i : ℕ)
def gP : Coeff := conv lP (evenLift (fun i => (c i)^2))
def hP : Coeff := conv lP (fun k => 2*conv gP gP k+4*evenLift (fun i => c i*gP i) k)
def lY (i : ℕ) : ℝ := i+1
def numY (i : ℕ) : ℝ := if i=0 then 0 else 2*(-1 : ℝ)^(i+1)/i-(if i=1 then 1 else 0)
def gY : Coeff := conv lY numY
def kerY (i : ℕ) : ℝ := 2*conv gY gY i+4*evenLift gY i
def intZ (a : Coeff) (i : ℕ) : ℝ := if i=0 then 0 else a (i-1)/i
def hY : Coeff := conv lY (intZ (conv (fun i => if i=0 then 1 else if i=1 then -2 else if i=2 then 1 else 0) kerY))
def g : Model → Coeff | .yule => fun n => gY (n-1) | .uniform => fun n => gP n / c n
def h : Model → Coeff | .yule => fun n => hY (n-1) | .uniform => fun n => hP n / c n
def alpha : Model → ℝ | .yule => 2-2*Real.log 2 | .uniform => 2-4/Real.pi
def normalCDF (x : ℝ) : ℝ := ∫ t in Set.Iic x, Real.exp (-t^2/2)/Real.sqrt (2*Real.pi)
def dist (M : Model) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact average M n (fun t => if ((t.j : ℝ)-n*alpha M)/Real.sqrt n ≤ x then 1 else 0)
def error (M : Model) (n : ℕ) : ℝ := by
  classical
  exact average M n (fun t => if decide (t.stairs ≤ 2/3) = decide (M = .yule) then 0 else 1)
abbrev Toll := ℕ → ℕ → ℝ

def Tree.additiveScore (t : Toll) : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.additiveScore t + r.additiveScore t + t l.size r.size

def additiveMean (M : Model) (t : Toll) (n : ℕ) := average M n (Tree.additiveScore t)
def additiveVariance (M : Model) (t : Toll) (n : ℕ) :=
  average M n (fun x => (x.additiveScore t - additiveMean M t n)^2)

def splitValue (M : Model) (t : Toll) (n i : ℕ) : ℝ :=
  t i (n-i) + additiveMean M t i + additiveMean M t (n-i)

def additiveRootMean (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * t i (k-i)

def additiveRootVariance (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * (splitValue M t k i - additiveMean M t k)^2

def Symmetric (t : Toll) : Prop := ∀ i j, t i j = t j i

def rogersToll (i j : ℕ) : ℝ := if i = j then 0 else 1


def thresholdGap (M : Model) (n : ℕ) (gap : ℝ) : Prop :=
  match M with
  | .yule => stairsMean M n + gap ≤ 2/3
  | .uniform => 2/3 + gap ≤ stairsMean M n

def limitVarianceFloor : Model → ℝ
  | .yule => 4/45
  | .uniform => 1/20


/-- Equal-size internal forks, including forks whose daughters differ in shape. -/
def Tree.balanced : Tree → ℕ
  | .leaf => 0
  | .fork l r => l.balanced + r.balanced + if l.size = r.size then 1 else 0

def balancedFirst (M : Model) (n : ℕ) : ℝ := average M n fun t => t.balanced

def balancedSecond (M : Model) (n : ℕ) : ℝ :=
  average M n fun t => (t.balanced : ℝ) * ((t.balanced : ℝ) - 1)

end Rogers
