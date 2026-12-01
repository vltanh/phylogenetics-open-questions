module
public import Mathlib
public noncomputable section
open scoped BigOperators Classical
namespace JointBalance

inductive Tree | leaf | fork (left right : Tree) deriving DecidableEq
def leaves : Tree → ℕ
| .leaf => 1
| .fork a b => leaves a + leaves b
def height : Tree → ℕ
| .leaf => 0
| .fork a b => max (height a) (height b) + 1
def trees : ℕ → List Tree
| 0 => [.leaf]
| m+1 => (List.finRange (m+1)).flatMap fun k =>
    (trees k.val).flatMap fun a => (trees (m-k.val)).map (Tree.fork a)
termination_by m => m
decreasing_by all_goals have := k.isLt; omega

def prob : Tree → ℝ
| .leaf => 1
| .fork a b => prob a * prob b / ((leaves a : ℝ) + leaves b - 1)
def expect (n : ℕ) (f : Tree → ℝ) :=
  ((trees (n-1)).map fun t => prob t * f t).sum
def cov (n : ℕ) (f g : Tree → ℝ) := expect n (fun t => f t * g t) - expect n f * expect n g
def sumT (f : Tree → ℝ) : Tree → ℝ
| .leaf => 0
| .fork a b => f (.fork a b) + sumT f a + sumT f b
def eligible (t : Tree) : ℝ := if 4 ≤ leaves t then 1 else 0
def raw : Tree → ℝ
| .leaf => 0
| .fork a b =>
  let n := leaves a + leaves b
  let m := (n+1)/2
  if 4 ≤ n then ((max (leaves a) (leaves b) : ℕ) - (m : ℝ)) / ((n : ℝ)-1-m) else 0
def corr (n : ℕ) : ℝ := if Even n then ((n : ℝ)-1)/n else 1
def wt : Tree → ℝ
| .leaf => 0
| .fork a b =>
  let n := leaves a + leaves b
  if 4 ≤ n then corr n * (if leaves a = leaves b then 2 else 1) else 0
def num (t : Tree) := corr (leaves t) * raw t
def g1 (t : Tree) := num t - eligible t/2
def g2 (t : Tree) := num t - wt t/2
def bToll (t : Tree) := (height t : ℝ)⁻¹
def bOne (t : Tree) := sumT bToll t - bToll t
def bSlope : ℝ := 2 * ∑' j : ℕ, expect (j+2) bToll / ((j+2 : ℕ) * (j+3 : ℝ))
def ratio1 (t : Tree) := sumT num t / sumT eligible t
def ratio2 (t : Tree) := sumT num t / sumT wt t

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Fin 3 → ℝ
def vec (n : ℕ) (t : Tree) : Vec :=
  ![(bOne t-bSlope*n)/Real.sqrt n, Real.sqrt n*(ratio1 t-1/2), Real.sqrt n*(ratio2 t-1/2)]
def dot (a b : Vec) : ℝ := ∑ i, a i * b i
def quad (m : Mat) (a : Vec) := ∑ i, ∑ j, a i * m i j * a j
def zetaNat (p : ℕ) : ℝ := ∑' k : ℕ, ((k+1 : ℕ) : ℝ)⁻¹ ^ p
def normalCF (X : ℕ → Tree → ℝ) (v : ℝ) :=
  ∀ a : ℝ, Filter.Tendsto (fun n => expect n (fun t => Real.cos (a*X n t)))
    Filter.atTop (nhds (Real.exp (-a^2*v/2))) ∧
  Filter.Tendsto (fun n => expect n (fun t => Real.sin (a*X n t))) Filter.atTop (nhds 0)
def rootG (i : Fin 2) : Tree → ℝ := if i = 0 then g1 else g2
def rootV (k : ℕ) (i j : Fin 2) := expect k (fun t => rootG i t * rootG j t)
def scaledSum (f : Tree → ℝ) (n : ℕ) (t : Tree) :=
  (sumT f t - expect n (sumT f)) / Real.sqrt n

end JointBalance

namespace JointBalanceChallenge
open JointBalance Filter Topology
open scoped BigOperators

theorem denominatorMeans (n : ℕ) (hn : 4 ≤ n) :
    expect n (sumT eligible) = (n : ℝ)/2-1 ∧ expect n (sumT wt) = (n : ℝ)/2-1 ∧
    expect n (sumT g1) = 0 ∧ expect n (sumT g2) = 0 := by
  sorry

theorem finiteCovariance (n : ℕ) (hn : 4 ≤ n) (i j : Fin 2) :
    cov n (sumT (rootG i)) (sumT (rootG j)) = rootV n i j +
      ∑ k ∈ Finset.Ico 4 n, 2*(n : ℝ)*rootV k i j/((k : ℝ)*(k+1)) := by
  sorry

theorem jointNormal : ∃ m : Mat, (∀ i j, m i j = m j i) ∧
    (∀ a : Vec, a ≠ 0 → 0 < quad m a) ∧
    (∀ a : Vec, normalCF (fun n t => dot a (vec n t)) (quad m a)) ∧
    (∀ i j, Filter.Tendsto (fun n => cov n (fun t => vec n t i) (fun t => vec n t j))
      Filter.atTop (nhds (m i j))) ∧
    m 1 1 = 55/27 - 16*Real.log 2/9 - zetaNat 2/3 ∧
    m 1 2 = 2*Real.log 2/9 - 7/54 + zetaNat 2/6 ∧
    m 2 2 = 74*Real.log 2/9 - 224/27 + 13*zetaNat 2/6 - zetaNat 3/2 := by
  sorry

theorem boundedContraction (f : Tree → ℝ) (leaf : f .leaf = 0)
    (bounded : ∃ c : ℝ, ∀ t, |f t| ≤ c) (v : ℝ)
    (limit : Filter.Tendsto (fun n => cov n (sumT f) (sumT f)/(n : ℝ)) Filter.atTop (nhds v)) :
    normalCF (scaledSum f) v ∧ ∃ c : ℝ, ∀ n, 0 < n →
      expect n (fun t => (scaledSum f n t)^4) ≤ c := by
  sorry
end JointBalanceChallenge
