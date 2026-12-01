module
/- The plane-tree sampler is adapted from the companion package at
798d74c7a2b2b37a9970c6b97f28da165c664779 (Apache-2.0). -/
public import Mathlib

public noncomputable section
namespace WidthIncrease
open scoped BigOperators
open MeasureTheory

inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => 1 + max l.height r.height

def Tree.level : Tree → ℕ → ℕ
  | _, 0 => 1
  | .leaf, _+1 => 0
  | .fork l r, d+1 => l.level d + r.level d

def Tree.width (t : Tree) : ℕ :=
  (Finset.range (t.height+1)).sup t.level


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
/-- The maximum positive part equals the maximum signed increase when the root forks. -/
def Tree.gain (t : Tree) : ℕ :=
  (Finset.range t.height).sup (fun i => t.level (i+1) - t.level i)

def mean (M : Model) (n : ℕ) : ℝ := average M n (fun t => (t.gain : ℝ))
def variance (M : Model) (n : ℕ) : ℝ :=
  average M n (fun t => ((t.gain : ℝ) - mean M n)^2)

def capCount (M : Model) (n c : ℕ) : ℕ :=
  ∑ t ∈ allTrees n, if t.gain ≤ c then t.weight M else 0

def raw (M : Model) (n p : ℕ) : ℝ :=
  (∑ c ∈ Finset.Icc 1 (n/2), (c : ℝ)^p *
    ((capCount M n c : ℝ) - capCount M n (c-1))) / total M n

/-- Uniform breadth-first completion from s slots with k remaining forks. -/
def slots (c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => if k = 0 then 1 else 0
  | fuel+1, s, k =>
    if k = 0 then 1 else
    ∑ i ∈ Finset.Icc 1 (min s (min k ((s+c)/2))),
      s.choose i * slots c fuel (2*i) (k-i)

def frontier (M : Model) (c : ℕ) : ℕ → Bool → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, true, pending, _, _ =>
    if pending.isEmpty then 1 else frontier M c fuel false pending [] pending.length
  | fuel+1, false, pending, emitted, original =>
    if 2 * original + c < 2 * emitted.length then 0 else
    match pending with
    | [] => frontier M c fuel true emitted [] 0
    | s :: rest =>
      ∑ i ∈ Finset.Icc 1 (s-1), branchWeight M s i *
        frontier M c fuel false rest
          (((i :: (s-i) :: emitted).filter (fun v => 1 < v)).mergeSort (· ≤ ·)) original

def pdaError (n : ℕ) : ℝ :=
  average .uniform n (fun t => if Real.sqrt n < (t.gain : ℝ) then 1 else 0)
def yuleError (n : ℕ) : ℝ :=
  average .yule n (fun t => if Real.sqrt n < (t.gain : ℝ) then 0 else 1)

def bfsWord (t : Tree) : List ℤ :=
  ((List.range (t.height+1)).flatMap fun d =>
    -- Words are ordered vertex-by-vertex within a generation; collecting signs
    -- recursively preserves the left-to-right order of the plane tree.
    let rec signs : Tree → ℕ → List ℤ
      | .leaf, 0 => [-1]
      | .leaf, _+1 => []
      | .fork _ _, 0 => [1]
      | .fork l r, e+1 => signs l e ++ signs r e
    signs t d)

def blockScale (w : List ℤ) : ℝ :=
  sSup {x | ∃ i k : ℕ, 0 < k ∧ i+k ≤ w.length ∧
    x = max 0 ((((w.drop i).take k).sum : ℝ) / Real.sqrt k)}

end WidthIncrease
