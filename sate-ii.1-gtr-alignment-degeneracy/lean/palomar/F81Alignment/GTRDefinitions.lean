module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open scoped BigOperators NNReal Matrix.Norms.Operator
namespace GTRAlignment

abbrev State := Fin 4

structure Frequencies where
  prob : State → ℝ
  positive : ∀ a, 0 < prob a
  total : ∑ a, prob a = 1

abbrev RateMatrix := Matrix State State ℝ

structure Generator where
  freq : Frequencies
  rate : RateMatrix
  offdiag : ∀ a b, a ≠ b → 0 ≤ rate a b
  row_sum : ∀ a, ∑ b, rate a b = 0
  reversible : ∀ a b, freq.prob a * rate a b = freq.prob b * rate b a

def canonicalIndex (n : ℕ) : State := ⟨n % 4, Nat.mod_lt n (Nat.succ_pos 3)⟩

abbrev Column := Fin 4 → Option State

abbrev Alignment := List Column

structure QuartetLengths where
  left₀ : ℝ≥0
  left₂ : ℝ≥0
  middle : ℝ≥0
  right₁ : ℝ≥0
  right₃ : ℝ≥0

def row (A : Alignment) (i : Fin 4) : List State := A.filterMap (fun c => c i)

def input : Fin 4 → List State :=
  ![[canonicalIndex 0, canonicalIndex 1], [canonicalIndex 0, canonicalIndex 1],
    [canonicalIndex 2, canonicalIndex 3], [canonicalIndex 2, canonicalIndex 3]]

def Fits (A : Alignment) : Prop := ∀ i, row A i = input i

def FullColumn (c : Column) : Prop := ∃ i, c i ≠ none

def NoAllGapColumns (A : Alignment) : Prop := ∀ c ∈ A, FullColumn c

def equalPendantLengths (middle pendant : ℝ≥0) : QuartetLengths :=
  ⟨pendant, pendant, middle, pendant, pendant⟩

def firstColumn : Column :=
  fun i => some (if i.val < 2 then canonicalIndex 0 else canonicalIndex 2)

def secondColumn : Column :=
  fun i => some (if i.val < 2 then canonicalIndex 1 else canonicalIndex 3)

def witnessAlignment : Alignment := [firstColumn, secondColumn]

def QuartetLengths.StrictlyPositive (l : QuartetLengths) : Prop :=
  0 < l.left₀ ∧ 0 < l.left₂ ∧ 0 < l.middle ∧ 0 < l.right₁ ∧ 0 < l.right₃

namespace Generator

def transition (G : Generator) (t : ℝ≥0) : RateMatrix :=
  NormedSpace.exp ((t : ℝ) • G.rate)

/-- Direct observations under the matrix exponential, without semigroup proof fields. -/
def rawEmission (G : Generator) (t : ℝ≥0) (x : State) : Option State → ℝ
  | none => 1
  | some a => G.transition t x a

/-- Direct matrix-exponential pruning on split {0,2}|{1,3}. -/
def pruningSite (G : Generator) (l : QuartetLengths) (c : Column) : ℝ :=
  ∑ x, G.freq.prob x *
    (G.rawEmission l.left₀ x (c (canonicalIndex 0)) * G.rawEmission l.left₂ x (c (canonicalIndex 2))) *
    (∑ y, G.transition l.middle x y *
      (G.rawEmission l.right₁ y (c (canonicalIndex 1)) * G.rawEmission l.right₃ y (c (canonicalIndex 3))))

/-- Direct matrix-exponential pruning on split {0,1}|{2,3}. -/
def pruningGoodSite (G : Generator) (l : QuartetLengths) (c : Column) : ℝ :=
  ∑ x, G.freq.prob x *
    (G.rawEmission l.left₀ x (c (canonicalIndex 0)) * G.rawEmission l.left₂ x (c (canonicalIndex 1))) *
    (∑ y, G.transition l.middle x y *
      (G.rawEmission l.right₁ y (c (canonicalIndex 2)) * G.rawEmission l.right₃ y (c (canonicalIndex 3))))

def pruningLikelihood (G : Generator) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (G.pruningSite l)).prod

def pruningGoodLikelihood (G : Generator) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (G.pruningGoodSite l)).prod

end Generator
namespace K2P

def uniform : Frequencies where
  prob := fun _ => 1 / 4
  positive := fun _ => by norm_num
  total := by norm_num [Fin.sum_univ_succ]

def rates : RateMatrix :=
  ![![-1027, 1, 1025, 1], ![1, -1027, 1, 1025],
    ![1025, 1, -1027, 1], ![1, 1025, 1, -1027]]

def generator : Generator where
  freq := uniform
  rate := rates
  offdiag := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num [rates] at *
  row_sum := by
    intro a
    fin_cases a <;> norm_num [rates, Fin.sum_univ_succ]
  reversible := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [uniform, rates]

def central : ℝ≥0 := ⟨1 / 256, by norm_num⟩

def pendant : ℝ≥0 := ⟨1 / (256 * 2052), by norm_num⟩

end K2P

def witnessLengths : QuartetLengths := equalPendantLengths K2P.central K2P.pendant

end GTRAlignment
