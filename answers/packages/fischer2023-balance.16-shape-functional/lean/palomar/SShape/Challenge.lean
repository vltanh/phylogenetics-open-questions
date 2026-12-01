module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
namespace SShape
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

def Tree.score : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.score+r.score+Real.log (l.size+r.size-1 : ℕ)

def Tree.hook : Tree → ℕ
  | .leaf => 1
  | .fork l r => (l.size+r.size-1)*l.hook*r.hook

def Tree.cherries : Tree → ℕ
  | .leaf => 0
  | .fork l r => l.cherries+r.cherries+(if l.size+r.size=2 then 1 else 0)

def cat (n : ℕ) := (2*n).choose n / (n+1)
def phi (n : ℕ) := ∏ j ∈ Finset.range (n-1), (2*j+1)

def prob (M : Model) (n i : ℕ) : ℝ :=
  match M with
  | .yule => (1 : ℝ)/(n-1 : ℕ)
  | .uniform => (cat (i-1) : ℝ)*cat (n-i-1)/cat (n-1)

def clade (M : Model) (n k : ℕ) : ℝ :=
  match M with
  | .yule => if k=n then 1 else 2*(n : ℝ)/(k*(k+1) : ℕ)
  | .uniform => (n.choose k : ℝ)*phi k*phi (n-k+1)/phi n

def mean (M : Model) (n : ℕ) := average M n Tree.score
def variance (M : Model) (n : ℕ) := average M n (fun t => (t.score-mean M n)^2)
def mu (M : Model) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, clade M n k*Real.log (k-1 : ℕ)
def rootVar (M : Model) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i*(mu M i+mu M (k-i)+Real.log (k-1 : ℕ)-mu M k)^2

def error (M : Model) (n : ℕ) : ℝ :=
  average M n (fun t => if (decide (t.hook≤cat (n-1)) = decide (M=.yule)) then 0 else 1)

def muConstant : ℝ := ∑' k : ℕ, (cat k : ℝ)/4^k*Real.log k

def normalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, Real.exp (-t^2/2)/Real.sqrt (2*Real.pi)

def standardizedCDF (M : Model) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact average M n (fun t => if (t.score-mean M n)/Real.sqrt (variance M n)≤x then 1 else 0)

end SShape

namespace SShapeChallenge
open SShape Filter Topology
open scoped BigOperators

theorem hook_identity (t : Tree) : t.score=Real.log t.hook := by
  sorry

theorem yule_probability (t : Tree) :
    (t.weight .yule : ℝ)/total .yule t.size=Real.exp (-t.score) := by
  sorry

theorem finite_mean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n=mu M n := by
  sorry

theorem finite_variance (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n=∑ k ∈ Finset.Icc 2 n, clade M n k*rootVar M k := by
  sorry

theorem uniform_mean_expansion : ∃ C : ℝ, ∀ n : ℕ, 1≤n →
    |mean .uniform n-muConstant*n+2*Real.sqrt (Real.pi*(n-1 : ℕ))|≤C := by
  sorry

theorem uniform_variance_limit :
    Tendsto (fun n : ℕ => variance .uniform n/((n : ℝ)*Real.log n)) atTop
      (𝓝 (8*(1-Real.log 2))) := by
  sorry

theorem standardized_limits (M : Model) (x : ℝ) :
    Tendsto (fun n : ℕ => standardizedCDF M n x) atTop (𝓝 (normalCDF x)) := by
  sorry

theorem plane_cherries (n j : ℕ) (hn : 2≤n) (hj : 1≤j ∧ 2*j≤n) :
    ((allTrees n).filter (fun t => t.cherries=j)).card =
      cat (j-1)*(n-2).choose (2*j-2)*2^(n-2*j) := by
  sorry

theorem exponential_test :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ M n, 1≤n →
      error M n ≤ A*Real.exp (-c*n) := by
  sorry
end SShapeChallenge
