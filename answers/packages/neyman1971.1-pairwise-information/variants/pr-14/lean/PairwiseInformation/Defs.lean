import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! The five equality classes of an aligned site on three taxa. -/
namespace PairwiseInformation

noncomputable section

@[ext] structure Counts where
  same : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  distinct : ℕ
  deriving DecidableEq, Repr

def Counts.total (c : Counts) : ℕ :=
  c.same + c.one + c.two + c.three + c.distinct

def Counts.d12 (c : Counts) : ℕ := c.one + c.two + c.distinct
def Counts.d13 (c : Counts) : ℕ := c.one + c.three + c.distinct
def Counts.d23 (c : Counts) : ℕ := c.two + c.three + c.distinct

def SameSummary (x y : Counts) : Prop :=
  x.total = y.total ∧ x.d12 = y.d12 ∧ x.d13 = y.d13 ∧ x.d23 = y.d23

@[ext] structure LogProfile where
  same : ℝ
  one : ℝ
  two : ℝ
  three : ℝ
  distinct : ℝ

def score (l : LogProfile) (c : Counts) : ℝ :=
  c.same * l.same + c.one * l.one + c.two * l.two +
    c.three * l.three + c.distinct * l.distinct

def contrast (l : LogProfile) : ℝ :=
  l.same - l.one - l.two - l.three + 2 * l.distinct

def logProfile (p : Fin 5 → ℝ) : LogProfile :=
  ⟨Real.log (p 0), Real.log (p 1), Real.log (p 2), Real.log (p 3), Real.log (p 4)⟩

def odds (p : Fin 5 → ℝ) : ℝ := p 0 * (p 4)^2 / (p 1 * p 2 * p 3)

/-- The positive finite-model likelihood-ratio criterion for sufficiency.
The multinomial coefficient and any parameter-only normalizer cancel. -/
def PairwiseSufficient {Θ : Type*} (n : ℕ) (l : Θ → LogProfile) : Prop :=
  ∀ θ η x y, x.total = n → SameSummary x y →
    score (l θ) x - score (l η) x = score (l θ) y - score (l η) y

def coefficient (c : Counts) : ℝ :=
  (Nat.factorial c.total : ℝ) /
    ((Nat.factorial c.same : ℝ) * Nat.factorial c.one * Nat.factorial c.two *
      Nat.factorial c.three * Nat.factorial c.distinct)

def weight (l : LogProfile) (c : Counts) : ℝ := coefficient c * Real.exp (score l c)

def lowerSlack (c : Counts) : ℕ := min c.same (c.distinct / 2)
def upperSlack (c : Counts) : ℕ := min c.one (min c.two c.three)

def shift (c : Counts) (k : ℤ) : Counts :=
  ⟨((c.same : ℤ) + k).toNat, ((c.one : ℤ) - k).toNat,
    ((c.two : ℤ) - k).toNat, ((c.three : ℤ) - k).toNat,
    ((c.distinct : ℤ) + 2*k).toNat⟩

/-- Enumeration linear in the alignment length, with no search through five-tuples. -/
def fibre (c : Counts) : Finset Counts :=
  (Finset.Icc (-(lowerSlack c : ℤ)) (upperSlack c : ℤ)).image (shift c)

end

end PairwiseInformation
