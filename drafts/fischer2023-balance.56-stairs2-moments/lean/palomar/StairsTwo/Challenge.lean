module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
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

theorem asymptoticMean (M : Model) : Tendsto (fun n : ℕ => Real.sqrt n*(mean M n-alpha M)) atTop (𝓝 0) := by
  sorry

theorem gaussian (M : Model) : ∃ v : ℝ, (match M with | .yule => (49/1620 : ℝ) | .uniform => 49/2880) ≤ v ∧ Tendsto (fun n : ℕ => (n : ℝ)*variance M n) atTop (𝓝 v) ∧ ∀ x : ℝ, Tendsto (fun n => dist M n x) atTop (𝓝 (normalCDF (x/Real.sqrt v))) := by
  sorry

theorem centerOrder : alpha .uniform < 1/2 ∧ (1/2 : ℝ) < alpha .yule := by
  sorry

theorem risk (M : Model) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  sorry
end StairsTwoChallenge
