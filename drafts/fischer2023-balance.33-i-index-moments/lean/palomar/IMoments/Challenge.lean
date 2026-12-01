module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
namespace IMoments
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

def toll (corrected : Bool) (i j : ℕ) : ℝ :=
  let n := i+j
  let c := (n+1)/2
  let t := if n<4 then 0 else ((max i j - c : ℕ) : ℝ)/(n-1-c : ℕ)
  if corrected && n%2=0 then (n-1 : ℝ)/n*t else t

def Tree.eligible : Tree → ℕ
  | .leaf => 0
  | .fork l r => l.eligible+r.eligible+(if 4≤l.size+r.size then 1 else 0)

def Tree.score (corr : Bool) : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.score corr+r.score corr+toll corr l.size r.size

def Tree.stat (corr means : Bool) (t : Tree) : ℝ :=
  if means then t.score corr/t.eligible else t.score corr

def moment (M : Model) (corr means : Bool) (n r : ℕ) :=
  average M n (fun t => (t.stat corr means)^r)

def variance (M : Model) (corr means : Bool) (n : ℕ) :=
  moment M corr means n 2-(moment M corr means n 1)^2

def cat (k : ℕ) := (2*k).choose k/(k+1)
def split (M : Model) (n i : ℕ) : ℝ :=
  match M with
  | .yule => (1 : ℝ)/(n-1 : ℕ)
  | .uniform => (cat (i-1) : ℝ)*cat (n-i-1)/cat (n-1)

def marked (M : Model) (c : Bool) (n r : ℕ) : Polynomial ℝ :=
  ∑ t ∈ allTrees n, Polynomial.C ((t.weight M : ℝ)/total M n * (t.score c)^r) *
    Polynomial.X^t.eligible

def combine (M : Model) (c : Bool) (n i r : ℕ) : Polynomial ℝ :=
  let j := n-i
  let a := marked M c i
  let b := marked M c j
  let t := Polynomial.C (toll c i j)
  let u := a 1 * b 0 + a 0 * b 1
  match r with
  | 0 => a 0 * b 0
  | 1 => u+t*a 0*b 0
  | _ => a 2*b 0+a 0*b 2+2*a 1*b 1+2*t*u+t^2*a 0*b 0

def rootScore (c : Bool) : Tree → ℝ
  | .leaf => 0
  | .fork l r => toll c l.size r.size

def rootMoment (M : Model) (c : Bool) (n r : ℕ) :=
  ∑ i ∈ Finset.Ico 1 n, split M n i*(toll c i (n-i))^r

def yuleLimit (c : Bool) : ℝ := if c then 1/2 else 2*Real.log 2-5/6
def uniformLimit (c : Bool) : ℝ :=
  (8/5 : ℝ)*∑' j : ℕ, (cat (j+3) : ℝ)/4^(j+3)*rootMoment .uniform c (j+4) 1

end IMoments

namespace IMomentsChallenge
open IMoments Filter Topology
open scoped BigOperators

theorem five_yule : moment .yule false true 5 1 = 5/12 ∧
    moment .yule true true 5 1 = 3/8 := by
  sorry

theorem root_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 4 ≤ n) :
    average M n (fun t => (rootScore c t)^r) = rootMoment M c n r := by
  sorry

theorem marked_recursion (M : Model) (c : Bool) (n r : ℕ) (hn : 2 ≤ n) (hr : r ≤ 2) :
    marked M c n r = Polynomial.X^(if 4≤n then 1 else 0) *
      ∑ i ∈ Finset.Ico 1 n, Polynomial.C (split M n i) * combine M c n i r := by
  sorry

theorem total_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c false n r = (marked M c n r).eval 1 := by
  sorry

theorem mean_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c true n r = ∑ k ∈ Finset.Icc 1 n, (marked M c n r).coeff k/(k : ℝ)^r := by
  sorry

theorem eligible_lower_bound (t : Tree) : t.size ≤ 3*(t.eligible+1) := by
  sorry

theorem corrected_yule_total (n : ℕ) (hn : 4 ≤ n) :
    moment .yule true false n 1 = (n : ℝ)/4-1/2 := by
  sorry

theorem yule_bias_rate (c : Bool) : ∃ C : ℝ, ∀ n : ℕ, 4≤n →
    |moment .yule c true n 1-yuleLimit c| ≤ C/n := by
  sorry

theorem yule_variance_rate (c : Bool) : ∃ C : ℝ, ∀ n : ℕ, 4≤n →
    variance .yule c true n ≤ C/n := by
  sorry

theorem uniform_quadratic_limit (c : Bool) :
    Tendsto (fun n : ℕ => average .uniform n (fun t => (t.stat c true-uniformLimit c)^2))
      atTop (𝓝 0) := by
  sorry
end IMomentsChallenge
