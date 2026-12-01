module
public import Mathlib
public noncomputable section
open scoped BigOperators Classical
namespace ModelCov

inductive Tree | leaf | fork (left right : Tree) deriving DecidableEq
def leaves : Tree → ℕ
| .leaf => 1
| .fork a b => leaves a + leaves b
def trees : ℕ → List Tree
| 0 => [.leaf]
| m+1 => (List.finRange (m+1)).flatMap fun k =>
    (trees k.val).flatMap fun a => (trees (m-k.val)).map (Tree.fork a)
termination_by m => m
decreasing_by all_goals have := k.isLt; omega

abbrev Law := ℕ → ℕ → ℝ
abbrev Weight := ℕ × ℕ → ℝ
def pair (a b : ℕ) : ℕ × ℕ := (min a b,max a b)
def valid (q : Law) :=
  (∀ k i, 0 ≤ q k i) ∧ (∀ k i, i = 0 ∨ k ≤ i → q k i = 0) ∧
  ∀ k, 2 ≤ k → (∑ i ∈ Finset.Ico 1 k, q k i) = 1
def prob (q : Law) : Tree → ℝ
| .leaf => 1
| .fork a b => q (leaves a+leaves b) (leaves a) * prob q a * prob q b
def avg (q : Law) (n : ℕ) (f : Tree → ℝ) :=
  ((trees (n-1)).map fun t => prob q t * f t).sum
def feature (f : Weight) : Tree → ℝ
| .leaf => 0
| .fork a b => f (pair (leaves a) (leaves b)) + feature f a + feature f b
def unitW (p : ℕ × ℕ) : Weight := fun z => if z = p then 1 else 0
def sizeW (k : ℕ) : Weight := fun z => if z.1+z.2 = k then 1 else 0
def mean (q : Law) (f : Weight) (n : ℕ) := avg q n (feature f)
def cov (q : Law) (n : ℕ) (f g : Weight) :=
  avg q n (fun t => feature f t * feature g t) - mean q f n * mean q g n
def clades (q : Law) (n k : ℕ) := mean q (sizeW k) n
def resid (q : Law) (f : Weight) (k i : ℕ) :=
  f (pair i (k-i)) + mean q f i + mean q f (k-i) - mean q f k
def unordered (q : Law) (a b : ℕ) :=
  if a ≤ b then q (a+b) a + (if a < b then q (a+b) b else 0) else 0
def supported (q : Law) (n a b : ℕ) := 1 ≤ a ∧ a ≤ b ∧ a+b ≤ n ∧
  0 < clades q n (a+b) ∧ 0 < unordered q a b
def catalanShapes (k : ℕ) : ℕ := if k = 0 then 0 else (2*(k-1)).choose (k-1) / k
def pda : Law := fun k i =>
  if 1 ≤ i ∧ i < k then (catalanShapes i : ℝ)*catalanShapes (k-i)/catalanShapes k else 0
def rooted (u : ℕ × ℕ) : ℝ :=
  (if u.1 = u.2 then 1 else 2) * (catalanShapes u.1 : ℝ) * catalanShapes u.2
def pdaMean (n : ℕ) (u : ℕ × ℕ) : ℝ :=
  if u.1+u.2 ≤ n then
    let t := n-(u.1+u.2)+1
    (t : ℝ)*catalanShapes t*rooted u/catalanShapes n
  else 0
def disjointTerm (n : ℕ) (u v : ℕ × ℕ) : ℝ :=
  if u.1+u.2+v.1+v.2 ≤ n then
    let j := n-(u.1+u.2+v.1+v.2)+2
    (j : ℝ)*(j-1)*catalanShapes j*rooted u*rooted v/catalanShapes n
  else 0
abbrev Coord (n : ℕ) := Fin (n+1) × Fin (n+1)
def index {n : ℕ} (p : Coord n) : ℕ × ℕ := (p.1.val,p.2.val)
def daughterMatrix (q : Law) (n : ℕ) : Matrix (Coord n) (Coord n) ℝ :=
  fun u v => cov q n (unitW (index u)) (unitW (index v))
def cladeMatrix (q : Law) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => cov q n (sizeW i.val) (sizeW j.val)
def dCount (q : Law) (n : ℕ) := (Finset.univ.filter fun u : Coord n =>
  supported q n u.1.val u.2.val).card
def rCount (q : Law) (n : ℕ) := ((Finset.Icc 2 n).filter fun k => 0 < clades q n k).card
def fullSupport (q : Law) (n : ℕ) :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ b → a+b ≤ n → 0 < unordered q a b

open MeasureTheory
def mixedQ (μ : Measure ℝ) : Law := fun k i =>
  if 1 ≤ i ∧ i < k then
    ((k-2).choose (i-1) : ℝ) * ∫ x, x^(i-1)*(1-x)^(k-i-1) ∂μ
  else 0

inductive MassTree | leaf (mass : ℝ) | fork (left right : MassTree)
def forget : MassTree → Tree
| .leaf _ => .leaf
| .fork a b => .fork (forget a) (forget b)
def step (μ : Measure ℝ) : MassTree → (MassTree → ℝ) → ℝ
| .leaf m, f => m * ∫ x, f (.fork (.leaf (m*x)) (.leaf (m*(1-x)))) ∂μ
| .fork a b, f => step μ a (fun t => f (.fork t b)) + step μ b (fun t => f (.fork a t))
def growth (μ : Measure ℝ) : ℕ → MassTree → (Tree → ℝ) → ℝ
| 0, t, f => f (forget t)
| k+1, t, f => step μ t (fun u => growth μ k u f)

end ModelCov

namespace ModelCovChallenge
open ModelCov Filter Topology
open scoped BigOperators

theorem daughterMean (q : Law) (hq : valid q) (n a b : ℕ) (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    mean q (unitW (a,b)) n = clades q n (a+b) * unordered q a b := by
  sorry

theorem residualCovariance (q : Law) (hq : valid q) (n : ℕ) (hn : 1 ≤ n) (f g : Weight) :
    cov q n f g =
      ∑ k ∈ Finset.Icc 2 n, clades q n k *
        ∑ i ∈ Finset.Ico 1 k, q k i * resid q f k i * resid q g k i := by
  sorry

theorem biasedGrowth (μ : Measure ℝ) (hm : IsProbabilityMeasure μ)
    (range : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (hn : 1 ≤ n) (f : Tree → ℝ) :
    valid (mixedQ μ) ∧ growth μ (n-1) (.leaf 1) f = avg (mixedQ μ) n f := by
  sorry

theorem flatMean (n : ℕ) (u : ℕ × ℕ) (hn : 1 ≤ n) (hu : 1 ≤ u.1 ∧ u.1 ≤ u.2) :
    mean pda (unitW u) n = pdaMean n u := by
  sorry

theorem flatCovariance (n : ℕ) (u v : ℕ × ℕ) (hn : 1 ≤ n)
    (hu : 1 ≤ u.1 ∧ u.1 ≤ u.2) (hv : 1 ≤ v.1 ∧ v.1 ≤ v.2) :
    cov pda n (unitW u) (unitW v) = (if u=v then pdaMean n u else 0) +
      pdaMean n u * (pdaMean u.1 v + pdaMean u.2 v) +
      pdaMean n v * (pdaMean v.1 u + pdaMean v.2 u) + disjointTerm n u v -
      pdaMean n u * pdaMean n v := by
  sorry

theorem zeroDirections (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) (f : Weight) :
    cov q n f f = 0 ↔ ∃ h : ℕ → ℝ, h 1 = 0 ∧ ∀ a b, supported q n a b →
      f (a,b) = h (a+b) - h a - h b := by
  sorry

theorem supportedRank (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) :
    (daughterMatrix q n).rank = dCount q n - rCount q n := by
  sorry

theorem fullRanks (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) (all : fullSupport q n) :
    (daughterMatrix q n).rank = n^2/4 - (n-1) ∧ (cladeMatrix q n).rank = n-3 := by
  sorry
end ModelCovChallenge
