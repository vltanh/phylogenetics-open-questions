module
public import Mathlib
public section

namespace CollessCore

/-- Internal tags are zero for original shapes and branching levels for a core. -/
inductive Tree where
  | leaf
  | fork (tag : ℕ) (left right : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork _ a b => a.leaves + b.leaves

def Tree.code : Tree → ℕ
  | .leaf => 0
  | .fork r a b => (Nat.pair r (Nat.pair a.code b.code)).succ

def Tree.canonical : Tree → Prop
  | .leaf => True
  | .fork _ a b => a.canonical ∧ b.canonical ∧ a.code ≤ b.code

def Tree.tags : Tree → Finset ℕ
  | .leaf => ∅
  | .fork r a b => insert r (a.tags ∪ b.tags)

/-- The Colless score of the underlying tree, independent of tags. -/
def Tree.colless : Tree → ℕ
  | .leaf => 0
  | .fork _ a b => a.colless + b.colless + (a.leaves - b.leaves) + (b.leaves - a.leaves)

def ShapeAt (n : ℕ) (t : Tree) : Prop :=
  t.canonical ∧ t.tags ⊆ {0} ∧ t.leaves = n

def Minimizer (n : ℕ) (t : Tree) : Prop :=
  ShapeAt n t ∧ ∀ u : Tree, ShapeAt n u → t.colless ≤ u.colless

noncomputable def count (n : ℕ) : ℕ := Nat.card {t : Tree // Minimizer n t}

def digitSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((Finset.range (i+1)).filter (fun j => i.testBit j = true)).card

def Admissible (a b : ℕ) : Prop :=
  digitSum (a+b) = digitSum a + digitSum b + min a b

def Tree.admissible : Tree → Prop
  | .leaf => True
  | .fork _ a b => a.admissible ∧ b.admissible ∧ Admissible a.leaves b.leaves

def Tree.increasing : Tree → Prop
  | .leaf => True
  | .fork r a b => a.increasing ∧ b.increasing ∧ ∀ j ∈ a.tags ∪ b.tags, r < j

def RankedCore (s j : ℕ) (t : Tree) : Prop :=
  t.canonical ∧ t.leaves = s ∧ t.admissible ∧ t.increasing ∧ t.tags = Finset.range j

noncomputable def coefficient (s j : ℕ) : ℕ := Nat.card {t : Tree // RankedCore s j t}

def Perfect : ℕ → Tree → Prop
  | 0, .leaf => True
  | m+1, .fork _ a b => Perfect m a ∧ Perfect m b
  | _, _ => False

/-- Numerators on the same dyadic ray are multiplied by two at each step. -/
noncomputable def rayTerm (q p m : ℕ) : ℝ :=
  Real.log (count (2^m * (2^q+p)) : ℝ) / (2 : ℝ)^(m+q)

/-- The supremum of the lower, monotone sequence; the limit theorem identifies it. -/
noncomputable def entropy (q p : ℕ) : ℝ :=
  sSup (Set.range fun m : ℕ => rayTerm q p m - Real.log 2 / (2 : ℝ)^(m+q))

def powerRow : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, k => ∑ i ∈ Finset.range (k+1), (powerRow m i + 1).choose 2

/-- The finite Takagi sum at p/2^q; all omitted summands have integer arguments. -/
noncomputable def takagiDyadic (q p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range q,
    let residue : ℕ := (2^i * p) % (2^q)
    (min residue (2^q-residue) : ℕ) / ((2 : ℝ)^q * (2 : ℝ)^i)

end CollessCore

namespace CollessCoreChallenge
open CollessCore

theorem positive_formula (h s : ℕ) (hs : 0 < s) (hc : s ≤ 2^h) :
    count (2^h+s) = ∑ j ∈ Finset.range s, h.choose j * coefficient s j := by
  sorry

theorem perfect_count (h : ℕ) : count (2^h) = 1 := by
  sorry

theorem reflection (h s : ℕ) (hs : s ≤ 2^h) :
    count (2^h+s) = count (2^(h+1)-s) := by
  sorry

theorem ray_limit (q p : ℕ) (hp : p ≤ 2^q) :
    Filter.Tendsto (rayTerm q p) Filter.atTop (nhds (entropy q p)) := by
  sorry

theorem representation (q p r u : ℕ) (hp : p ≤ 2^q) (hu : u ≤ 2^r)
    (he : p * 2^r = u * 2^q) : entropy q p = entropy r u := by
  sorry

theorem entropy_reflection (q p : ℕ) (hp : p ≤ 2^q) :
    entropy q p = entropy q (2^q-p) := by
  sorry

theorem endpoints (q : ℕ) : entropy q 0 = 0 ∧ entropy q (2^q) = 0 := by
  sorry

theorem positive_interior (q p : ℕ) (hp : 0 < p) (hq : p < 2^q) :
    0 < entropy q p := by
  sorry

theorem perfect_core (m : ℕ) (t : Tree) (hs : t.leaves = 2^m)
    (ha : t.admissible) : Perfect m t := by
  sorry

theorem compressed_count (m k : ℕ) : count (2^(m+k)+2^m) = powerRow m k := by
  sorry

theorem entropy_interval (m k : ℕ) :
    (Real.log (powerRow m k : ℝ) - Real.log 2) / (2 : ℝ)^m ≤ (2 : ℝ)^k * entropy k 1 ∧
    (2 : ℝ)^k * entropy k 1 ≤ (Real.log (powerRow m k : ℝ) + Real.log (k+1 : ℕ)) / (2 : ℝ)^m := by
  sorry

theorem endpoint_asymptotic :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

theorem takagi_endpoint (k : ℕ) : takagiDyadic k 1 = (k : ℝ) / (2 : ℝ)^k := by
  sorry

theorem score_profile_ratio :
    Filter.Tendsto (fun k : ℕ => entropy k 1 / takagiDyadic k 1) Filter.atTop (nhds 0) := by
  sorry

end CollessCoreChallenge
