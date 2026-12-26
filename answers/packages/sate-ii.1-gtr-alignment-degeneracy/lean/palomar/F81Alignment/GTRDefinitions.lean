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

abbrev matrixTransition (Q : RateMatrix) (t : ℝ) : RateMatrix :=
  NormedSpace.exp (t • Q)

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

def firstColumn : Column :=
  fun i => some (if i.val < 2 then canonicalIndex 0 else canonicalIndex 2)

def secondColumn : Column :=
  fun i => some (if i.val < 2 then canonicalIndex 1 else canonicalIndex 3)

def witnessAlignment : Alignment := [firstColumn, secondColumn]

namespace Generator

def transition (G : Generator) (t : ℝ≥0) : RateMatrix :=
  matrixTransition G.rate (t : ℝ)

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

def rates : RateMatrix :=
  ![![-1027, 1, 1025, 1], ![1, -1027, 1, 1025],
    ![1025, 1, -1027, 1], ![1, 1025, 1, -1027]]

end K2P

/-- Raw matrix-exponential emission, taking only numerical rate and time data. -/
def matrixEmission (Q : RateMatrix) (t : ℝ) (x : State) : Option State → ℝ
  | none => 1
  | some a => matrixTransition Q t x a

/-- Standard matching-quartet pruning with one internal and four equal pendant times. -/
def matrixGoodSite (prob : State → ℝ) (Q : RateMatrix) (m p : ℝ) (c : Column) : ℝ :=
  ∑ x, prob x *
    (matrixEmission Q p x (c (canonicalIndex 0)) * matrixEmission Q p x (c (canonicalIndex 1))) *
    (∑ y, matrixTransition Q m x y *
      (matrixEmission Q p y (c (canonicalIndex 2)) * matrixEmission Q p y (c (canonicalIndex 3))))

def matrixGoodLikelihood (prob : State → ℝ) (Q : RateMatrix) (m p : ℝ)
    (A : Alignment) : ℝ := (A.map (matrixGoodSite prob Q m p)).prod

def witnessFrequencies : State → ℝ := fun _ => 1 / 4
def witnessCentral : ℝ := 1 / 256
def witnessPendant : ℝ := 1 / (256 * 2052)

def witnessRawScore : ℝ :=
  matrixGoodLikelihood witnessFrequencies K2P.rates witnessCentral witnessPendant witnessAlignment

end GTRAlignment
