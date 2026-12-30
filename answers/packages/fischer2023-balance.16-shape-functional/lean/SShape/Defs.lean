module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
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

/-- Binary-search-tree skeletons store a key at every nonempty node. -/
inductive Skeleton where
  | empty
  | node (left right : Skeleton)

def Tree.skeleton : Tree → Skeleton
  | .leaf => .empty
  | .fork l r => .node l.skeleton r.skeleton

def Skeleton.externalTree : Skeleton → Tree
  | .empty => .leaf
  | .node l r => .fork l.externalTree r.externalTree

def Skeleton.keys : Skeleton → ℕ
  | .empty => 0
  | .node l r => l.keys + r.keys + 1

def Skeleton.shape : Skeleton → ℝ
  | .empty => 0
  | .node l r => l.shape + r.shape + Real.log (l.keys+r.keys+1 : ℕ)

abbrev Toll := ℕ → ℕ → ℝ

def Tree.index (t : Toll) : Tree → ℝ
  | .leaf => 0
  | .fork l r => l.index t + r.index t + t l.size r.size

def tollMean (M : Model) (t : Toll) (n : ℕ) := average M n (Tree.index t)
def tollVariance (M : Model) (t : Toll) (n : ℕ) :=
  average M n (fun x => (x.index t - tollMean M t n)^2)

def splitValue (M : Model) (t : Toll) (n i : ℕ) : ℝ :=
  t i (n-i) + tollMean M t i + tollMean M t (n-i)

def rootMean (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * t i (k-i)

def rootVariance (M : Model) (t : Toll) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, prob M k i * (splitValue M t k i - tollMean M t k)^2

def cladeSum (M : Model) (n : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, clade M n k * h k

end SShape
