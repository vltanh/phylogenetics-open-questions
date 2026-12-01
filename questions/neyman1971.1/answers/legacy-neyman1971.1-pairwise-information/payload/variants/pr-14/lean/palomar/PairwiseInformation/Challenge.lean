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

namespace PairwiseInformation
noncomputable section

def reducedWeight (x : Counts) (b : ℝ) (y : Counts) : ℝ :=
  coefficient y * Real.exp (((y.same : ℝ) - x.same) * b)

def partition (s : Finset Counts) (x : Counts) (b : ℝ) : ℝ :=
  ∑ y ∈ s, reducedWeight x b y

def conditional (s : Finset Counts) (x : Counts) (b : ℝ) (y : Counts) : ℝ :=
  reducedWeight x b y / partition s x b

def conditionalMean (s : Finset Counts) (x : Counts) (b : ℝ) : ℝ :=
  ∑ y ∈ s, conditional s x b y * ((y.same : ℝ) - x.same)

def conditionalKL (s : Finset Counts) (x : Counts) (b g : ℝ) : ℝ :=
  ∑ y ∈ s, conditional s x b y *
    Real.log (conditional s x b y / conditional s x g y)


end

end PairwiseInformation

namespace PairwiseInformationChallenge
open PairwiseInformation

theorem sameSummary_iff (x y : Counts) : SameSummary x y ↔
    ∃ k : ℤ, (y.same : ℤ) = x.same + k ∧
      (y.one : ℤ) = x.one - k ∧ (y.two : ℤ) = x.two - k ∧
      (y.three : ℤ) = x.three - k ∧ (y.distinct : ℤ) = x.distinct + 2*k := by
  sorry

theorem mem_fibre (x y : Counts) : y ∈ fibre x ↔ SameSummary x y := by
  sorry

theorem fibre_card (x : Counts) :
    (fibre x).card = upperSlack x + lowerSlack x + 1 := by
  sorry

theorem fibre_card_le (x : Counts) : (fibre x).card ≤ x.total / 3 + 1 := by
  sorry

theorem fibre_card_sharp (n : ℕ) :
    ∃ x : Counts, x.total = n ∧ (fibre x).card = n / 3 + 1 := by
  sorry

theorem recover_with_one_count {x y : Counts} (h : SameSummary x y)
    (h0 : x.same = y.same) : x = y := by
  sorry

theorem small_sample_injective {x y : Counts} (h : SameSummary x y)
    (hn : x.total < 3) : x = y := by
  sorry

theorem binary_counts_injective {x y : Counts} (h : SameSummary x y)
    (hx : x.distinct = 0) (hy : y.distinct = 0) : x = y := by
  sorry

theorem pairwise_sufficient_iff {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (l : Θ → LogProfile) :
    PairwiseSufficient n l ↔ ∀ θ η, contrast (l θ) = contrast (l η) := by
  sorry

theorem small_sample_sufficient {Θ : Type*} (n : ℕ) (hn : n < 3)
    (l : Θ → LogProfile) : PairwiseSufficient n l := by
  sorry

theorem pairwise_sufficient_iff_odds {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (p : Θ → Fin 5 → ℝ) (hp : ∀ θ i, 0 < p θ i) :
    PairwiseSufficient n (fun θ => logProfile (p θ)) ↔
      ∀ θ η, odds (p θ) = odds (p η) := by
  sorry

theorem conditional_weight_formula (s : Finset Counts) (x y : Counts)
    (hy : SameSummary x y) (hs : ∀ z ∈ s, SameSummary x z) (l : LogProfile) :
    weight l y / (∑ z ∈ s, weight l z) =
      (coefficient y * Real.exp (((y.same : ℝ) - x.same) * contrast l)) /
      (∑ z ∈ s, coefficient z * Real.exp (((z.same : ℝ) - x.same) * contrast l)) := by
  sorry

theorem conditional_fibre_formula (x y : Counts) (h : SameSummary x y) (l : LogProfile) :
    weight l y / (∑ z ∈ fibre x, weight l z) =
      conditional (fibre x) x (contrast l) y := by
  sorry

theorem conditional_KL_formula (s : Finset Counts) (hs : s.Nonempty)
    (x : Counts) (b g : ℝ) :
    conditionalKL s x b g =
      (b-g) * conditionalMean s x b + Real.log (partition s x g) -
        Real.log (partition s x b) := by
  sorry

end PairwiseInformationChallenge
