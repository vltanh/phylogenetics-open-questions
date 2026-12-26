module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
namespace StairsTwo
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
abbrev Coeff := ℕ → ℝ
def ratio (i j : ℕ) : ℝ := ((min i j : ℕ) : ℝ)/(max i j : ℕ)
def Tree.raw (w : Toll) : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.raw w+r.raw w+w l.size r.size
def Tree.stairs (t : Tree) := t.raw ratio / (t.size-1 : ℕ)
def mean (M : Model) (n : ℕ) := average M n Tree.stairs
def variance (M : Model) (n : ℕ) := average M n (fun t => (t.stairs-mean M n)^2)
def cat (i : ℕ) : ℝ := (((2*i).choose i : ℕ) : ℝ)/(i+1)
def tcoeff (M : Model) (i : ℕ) : ℝ := if i=0 then 0 else match M with | .yule => 1 | .uniform => cat (i-1)
def conv (a b : Coeff) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), a i * b (n-i)
def bilinear (w : Toll) (a b : Coeff) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, w i (n-i)*a i*b (n-i)
def K (M : Model) (q : Coeff) : Coeff := match M with
  | .uniform => conv (fun i => ((2*i).choose i : ℕ)) q
  | .yule => conv (fun i => (i : ℝ)+1) (fun i =>
      if i<2 then 0 else (q i - 2*q (i-1) + q (i-2))/(i-1 : ℕ))
def G (M : Model) (w : Toll) : Coeff := K M (bilinear w (tcoeff M) (tcoeff M))
def H (M : Model) (w : Toll) : Coeff :=
  K M (fun i => 2*conv (G M w) (G M w) i + 4*bilinear w (G M w) (tcoeff M) i +
    bilinear (fun a b => (w a b)^2) (tcoeff M) (tcoeff M) i)
def factors {r : ℕ} (a b : Fin r → Coeff) (i j : ℕ) : ℝ :=
  ∑ k, a k (min i j)*b k (max i j)
def triangle (a b X Y : Coeff) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, if i<n-i then a i*b (n-i)*(X i*Y (n-i)+Y i*X (n-i))
    else if i=n-i then a i*b i*X i*Y i else 0
def alpha : Model → ℝ | .yule => Real.pi^2/6-1 | .uniform => 3-8/Real.pi
def normalCDF (x : ℝ) : ℝ := ∫ t in Set.Iic x, Real.exp (-t^2/2)/Real.sqrt (2*Real.pi)
def dist (M : Model) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact average M n (fun t => if Real.sqrt n*(t.stairs-alpha M) ≤ x then 1 else 0)
def error (M : Model) (n : ℕ) : ℝ := by
  classical
  exact average M n (fun t => if decide (1/2<t.stairs) = decide (M = .yule) then 0 else 1)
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

abbrev Tree.additiveScore (w : Toll) (t : Tree) : ℝ := t.raw w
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

end StairsTwo

namespace StairsTwoChallenge
open StairsTwo Filter Topology
open scoped BigOperators

theorem finiteFirst (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (Tree.raw w) = G M w n / tcoeff M n := by
  sorry

theorem finiteSecond (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (fun t => (t.raw w)^2) = H M w n / tcoeff M n := by
  sorry

theorem triangleIdentity {r : ℕ} (a b : Fin r → Coeff) (X Y : Coeff) (n : ℕ) : bilinear (factors a b) X Y n = ∑ k, triangle (a k) (b k) X Y n := by
  sorry

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = (G M ratio n / tcoeff M n)/(n-1 : ℕ) ∧ variance M n = (H M ratio n / tcoeff M n-(G M ratio n / tcoeff M n)^2)/((n-1 : ℕ) : ℝ)^2 := by
  sorry

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (49/1620 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .yule n ∧ (49/2880 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .uniform n := by
  sorry

theorem centerOrder : alpha .uniform < 1/2 ∧ (1/2 : ℝ) < alpha .yule := by
  sorry

theorem mean_scale (M : Model) (n : ℕ) : mean M n = additiveMean M ratio n / (n-1 : ℕ) := by
  sorry

theorem variance_scale (M : Model) (n : ℕ) :
    variance M n = additiveVariance M ratio n / ((n-1 : ℕ) : ℝ)^2 := by
  sorry

theorem limitVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    (if M = .yule then (49/1620 : ℝ) else 49/2880) ≤ v := by
  sorry

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : if M = .yule then 1/2 + gap ≤ mean M n else mean M n + gap ≤ 1/2) :
    error M n ≤ variance M n / gap^2 := by
  sorry

theorem risk_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  sorry

end StairsTwoChallenge
