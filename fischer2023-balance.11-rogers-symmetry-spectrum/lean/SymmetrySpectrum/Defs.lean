module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace SymmetrySpectrum

/-- Ordered presentations of full rooted binary tree shapes. -/
inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

/-- Two presentations describe the same unlabelled shape when daughter swaps suffice. -/
inductive Same : Tree → Tree → Prop where
  | leaf : Same .leaf .leaf
  | plain {a b c d : Tree} : Same a c → Same b d → Same (.fork a b) (.fork c d)
  | swap {a b c d : Tree} : Same a d → Same b c → Same (.fork a b) (.fork c d)

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def perfect : ℕ → Tree
  | 0 => .leaf
  | k + 1 => .fork (perfect k) (perfect k)

def j : Tree → ℕ
  | .leaf => 0
  | .fork a b => j a + j b + if leaves a = leaves b then 0 else 1

noncomputable def symmetryCost (a b : Tree) : ℕ :=
  @ite ℕ (Same a b) (Classical.propDecidable _) 0 1

noncomputable def sni : Tree → ℕ
  | .leaf => 0
  | .fork a b => sni a + sni b + symmetryCost a b

/-- A single spine attaching perfectly balanced blocks. -/
inductive PerfectSpine : Tree → Prop
  | block (k : ℕ) : PerfectSpine (perfect k)
  | attach {t : Tree} (h : PerfectSpine t) (k : ℕ) :
      PerfectSpine (.fork t (perfect k))

def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def Power (n : ℕ) : Prop := ∃ k : ℕ, n = 2^k

def admissible (n v : ℕ) : Prop :=
  weight n - 1 ≤ v ∧ v ≤ n - 2 ∧ ¬ (Power n ∧ v = 1)

def tally (φ : Tree → Tree → ℕ) : Tree → ℕ
  | .leaf => 0
  | .fork a b => tally φ a + tally φ b + φ a b

/-- Local scores between the two node indicators. -/
def Between (φ : Tree → Tree → ℕ) : Prop :=
  ∀ a b : Tree, φ a b ≤ 1 ∧ (leaves a ≠ leaves b → φ a b = 1) ∧ (Same a b → φ a b = 0)

def spectrum (n : ℕ) : Finset ℕ :=
  if weight n = 1 then (Finset.Icc (weight n - 1) (n - 2)).erase 1
  else Finset.Icc (weight n - 1) (n - 2)

end SymmetrySpectrum
-- END SHARED DEFINITIONS
