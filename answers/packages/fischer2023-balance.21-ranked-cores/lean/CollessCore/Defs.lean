module
public import Mathlib
@[expose] public section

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
