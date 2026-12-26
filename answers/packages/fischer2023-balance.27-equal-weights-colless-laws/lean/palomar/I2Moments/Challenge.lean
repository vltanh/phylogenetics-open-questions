module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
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
def error (M : Model) (n : ℕ) : ℝ :=
  average M n (fun t =>
    if @decide (t.index ≤ 1/((2 : ℕ) : ℝ)) (Classical.propDecidable _) = decide (M = .yule) then 0 else 1)

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/
def thresholdGap (M : Model) (n : ℕ) (gap : ℝ) : Prop :=
  match M with
  | .yule => mean M n + gap ≤ 1/2
  | .uniform => 1/2 + gap ≤ mean M n

def limitVarianceFloor : Model → ℝ
  | .yule => 4/45
  | .uniform => 1/20

end I2Moments

namespace I2MomentsChallenge
open I2Moments Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 3≤n) : mean M n = cladeSum M n (rootMean M) / (n-2 : ℕ) := by
  sorry

theorem finiteVariance (M : Model) (n : ℕ) (hn : 3≤n) : variance M n = cladeSum M n (rootVariance M) / ((n-2 : ℕ) : ℝ)^2 := by
  sorry

theorem small (M : Model) (n : ℕ) (hn : 1≤n ∧ n≤2) : mean M n=0 ∧ variance M n=0 := by
  sorry

theorem fourLeafBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .yule n ∧ (1/20 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .uniform n := by
  sorry

theorem yuleRootMean (k : ℕ) (hk : 3≤k) : rootMean .yule k = ((k/2 : ℕ) : ℝ)/(2*(k/2)-1 : ℕ) := by
  sorry

theorem differentCenters : alpha .yule < 1/2 ∧ (97/192 : ℝ) ≤ alpha .uniform := by
  sorry

theorem yuleMeanFour : mean .yule 4 = 2/3 := by
  sorry

theorem uncond_hasSum : HasSum uncond 1 := by
  sorry

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : thresholdGap M n gap) :
    error M n ≤ variance M n / gap^2 := by
  sorry

theorem limitingVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    limitVarianceFloor M ≤ v := by
  sorry

theorem thresholdError_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  sorry

end I2MomentsChallenge
