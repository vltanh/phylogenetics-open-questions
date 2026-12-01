module
public import Mathlib
public noncomputable section

namespace WidthProfiles

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def level (internal : Bool) : ℕ → Tree → ℕ
  | 0, .leaf => if internal then 0 else 1
  | 0, .fork _ _ => 1
  | _+1, .leaf => 0
  | h+1, .fork a b => level internal h a + level internal h b

def width (internal : Bool) (t : Tree) : ℕ :=
  (Finset.range t.leaves).sup (fun h => level internal h t)

inductive Model where | uniform | yule deriving DecidableEq

def kernel : Model → ℕ → ℕ → ℕ
  | .uniform, _, _ => 1
  | .yule, a, b => (a+b-2).choose (a-1)

def weight (m : Model) : Tree → ℕ
  | .leaf => 1
  | .fork a b => kernel m a.leaves b.leaves * weight m a * weight m b

def boundedTrees : ℕ → Finset Tree
  | 0 => {.leaf}
  | h+1 => let trees := boundedTrees h
           insert .leaf ((trees.product trees).image (fun p => Tree.fork p.1 p.2))

def shapes (n : ℕ) : Finset Tree :=
  (boundedTrees (n-1)).filter (fun t => t.leaves = n)

def total : Model → ℕ → ℕ
  | .yule, n => (n-1).factorial
  | .uniform, n => (2*(n-1)).choose (n-1) / n

def cdfMass (m : Model) (n c : ℕ) : ℕ :=
  ∑ t ∈ (shapes n).filter (fun t => width true t ≤ c), weight m t

def children (a b : ℕ) (q : List ℕ) : List ℕ :=
  (([a,b].filter (fun x => decide (1 < x))) ++ q).mergeSort (fun x y => decide (y ≤ x))

/-- Descending lists of the sizes of pending parents and emitted children.
One extra step suffices for each boundary between occupied levels. -/
def transfer (m : Model) (cap : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, [], q => if q.length > cap then 0 else
      if q.isEmpty then 1 else transfer m cap fuel q []
  | fuel+1, s::p, q => if q.length > cap then 0 else
      ∑ i ∈ Finset.range (s-1),
        kernel m (i+1) (s-i-1) * transfer m cap fuel p (children (i+1) (s-i-1) q)

def frontier (m : Model) (n cap : ℕ) : ℕ :=
  transfer m cap (2*n+2) [] (if n ≤ 1 then [] else [n])

def slots (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => if r = 0 then 1 else 0
  | fuel+1, t, r => if r = 0 then 1 else
      ∑ j ∈ Finset.range (min t (min cap r)),
        t.choose (j+1) * slots cap fuel (2*(j+1)) (r-(j+1))

def moment (m : Model) (n d : ℕ) : ℚ :=
  (∑ t ∈ shapes n, (weight m t : ℚ) * (width false t : ℚ)^d) / (total m n : ℚ)

def exactMoment (m : Model) (n d : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (n/2),
    (2*(j+1) : ℕ)^d * ((frontier m n (j+1) : ℚ) - frontier m n j)) / (total m n : ℚ)

def variance (m : Model) (n : ℕ) : ℚ := moment m n 2 - (moment m n 1)^2

end WidthProfiles

namespace WidthProfilesChallenge
open WidthProfiles

theorem next_level (h : ℕ) (t : Tree) : level false (h+1) t = 2*level true h t := by
  sorry

theorem all_width (t : Tree) (ht : 2 ≤ t.leaves) : width false t = 2*width true t := by
  sorry

theorem normalization (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    (∑ t ∈ shapes n, weight m t) = total m n := by
  sorry

theorem frontier_correct (m : Model) (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass m n cap = frontier m n cap := by
  sorry

theorem slots_correct (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass .uniform n cap = slots cap n 1 (n-1) := by
  sorry

theorem exact_moments (m : Model) (n d : ℕ) (hn : 2 ≤ n) :
    moment m n d = exactMoment m n d := by
  sorry

theorem exact_variance (m : Model) (n : ℕ) (hn : 2 ≤ n) :
    variance m n = exactMoment m n 2 - (exactMoment m n 1)^2 := by
  sorry

theorem singleton (m : Model) : moment m 1 1 = 1 ∧ variance m 1 = 0 := by
  sorry

theorem four_leaves :
    moment .uniform 4 1 = 12/5 ∧ variance .uniform 4 = 16/25 ∧
    moment .yule 4 1 = 8/3 ∧ variance .yule 4 = 8/9 := by
  sorry

theorem uniform_limits :
    Filter.Tendsto (fun m : ℕ => (moment .uniform (m+1) 1 : ℝ) / Real.sqrt m)
      Filter.atTop (nhds (Real.sqrt Real.pi)) ∧
    Filter.Tendsto (fun m : ℕ => (variance .uniform (m+1) : ℝ) / m)
      Filter.atTop (nhds (Real.pi^2 / 3 - Real.pi)) := by
  sorry

theorem skeleton_limit (t : ℕ → Tree) (ht : ∀ m, (t m).leaves = m+1)
    (h : Filter.Tendsto (fun m : ℕ => (width true (t m) : ℝ) *
      Real.sqrt (4 * Real.pi * Real.log m) / m) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => (width false (t m) : ℝ) *
      Real.sqrt (Real.pi * Real.log m) / m) Filter.atTop (nhds 1) := by
  sorry

end WidthProfilesChallenge
