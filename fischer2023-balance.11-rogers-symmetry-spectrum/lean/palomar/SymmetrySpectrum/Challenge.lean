module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

/-! # The common spectrum of Rogers' J and the symmetry nodes index

A tree is a full rooted binary tree, represented by an ordered presentation. The relation
`Same` identifies presentations with the same unordered shape through recursive exchange of
daughters. The Rogers statistic `j` counts internal nodes with unequal daughter leaf counts.
The symmetry nodes statistic `sni` counts internal nodes with nonisomorphic daughters.

For a positive leaf count `n`, each statistic takes the natural numbers from
binary weight minus one to `n-2`, with subtraction truncated at zero.
The value 1 is excluded at powers of two. This exclusion changes the interval only for
powers of two of size at least 4. Every value has a common witness built by grafting perfect
tree blocks along one spine. Consequently every natural-valued function bounded pointwise by
the two statistics also has this spectrum.

The four-leaf case provides a numerical check on the definitions. It has spectrum {0,2}.
There are no external hypotheses.
-/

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

namespace SymmetrySpectrumChallenge

open SymmetrySpectrum

/-- The supports of both individual indices. -/
theorem equal_spectra (n v : ℕ) (positive : 0 < n) :
    ((∃ t : Tree, leaves t = n ∧ j t = v) ↔ admissible n v) ∧
    ((∃ t : Tree, leaves t = n ∧ sni t = v) ↔ admissible n v) := by
  sorry

/-- One common realizing tree, built by grafting perfect blocks along a spine. -/
theorem simultaneous_spectrum (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ PerfectSpine t ∧ j t = v ∧ sni t = v ∧
        ∀ f : Tree → ℕ, (∀ u : Tree, j u ≤ f u ∧ f u ≤ sni u) → f t = v) ↔ admissible n v := by
  sorry

/-- Each integer-valued statistic lying between the two indices has the same support. -/
theorem sandwiched_spectrum (f : Tree → ℕ) (bound : ∀ t : Tree, j t ≤ f t ∧ f t ≤ sni t)
    (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ f t = v) ↔ admissible n v := by
  sorry

/-- The explicit finite set of values realizes the spectrum predicate. -/
theorem spectrum_mem (n v : ℕ) : v ∈ spectrum n ↔ admissible n v := by
  sorry

/-- The number of attainable values. -/
theorem card_spectrum (n : ℕ) (size : 2 ≤ n) :
    (spectrum n).card = n - weight n - (if weight n = 1 ∧ 4 ≤ n then 1 else 0) := by
  sorry

/-- Base check for the smallest exceptional order. -/
theorem spectrum_four : spectrum 4 = {0, 2} := by
  sorry

end SymmetrySpectrumChallenge
