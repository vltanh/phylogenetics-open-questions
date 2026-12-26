module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
namespace CPMoments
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
def h (x : ℕ) := 1+x.choose 2
def combine (x y : ℕ) := h (max x y)+min x y
def Tree.rank : Tree → ℕ
  | .leaf => 1
  | .fork l r => combine l.rank r.rank
def support (s : ℕ) := (allTrees s).image Tree.rank
def cuts (d : ℕ) := (Finset.Icc 1 d).biUnion support
abbrev Moments := ℕ → ℝ
def on (M : Model) (s : ℕ) (B : ℕ → Prop) (f : ℕ → ℕ) (j : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ allTrees s, if B t.rank then (t.weight M : ℝ)*(f t.rank : ℝ)^j else 0
def raw (M : Model) (s j : ℕ) := average M s (fun t => (t.rank : ℝ)^j)
def variance (M : Model) (s : ℕ) := raw M s 2 - (raw M s 1)^2
def prob (M : Model) (s x : ℕ) := average M s (fun t => if t.rank=x then 1 else 0)
def power (x j : ℕ) : ℝ := (x : ℝ)^j
def star (u v : Moments) (j : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (j+1), (j.choose d : ℝ)*u d*v (j-d)
def joint (M : Model) (i j : ℕ) (cond : ℕ → ℕ → Prop) (k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ allTrees i, ∑ b ∈ allTrees j, if cond a.rank b.rank then
    (a.weight M : ℝ)*b.weight M*(combine a.rank b.rank : ℝ)^k else 0
def boundary (M : Model) (i j x b k : ℕ) : ℝ :=
  let p := on M i (·=x) id 0
  let q := on M j (·=x) id 0
  star (power (h x)) (fun d => p*on M j (·≤b) id d + q*on M i (·≤b) id d) k -
   (if b=x then p*q*power (h x+x) k else 0)
def g (x : ℕ) := h x+1
def catRank (n : ℕ) := g^[n-5] 12
def pseudoRank (n : ℕ) := g^[n-5] 8
def thirdRank (n : ℕ) := g^[n-5] 6
def pcat (M : Model) (n : ℕ) := prob M n (catRank n)
def ppseudo (M : Model) (n : ℕ) := prob M n (pseudoRank n)
def remainder (M : Model) (n j : ℕ) : ℝ :=
  raw M n j-pcat M n*(catRank n : ℝ)^j-ppseudo M n*(pseudoRank n : ℝ)^j
end CPMoments
