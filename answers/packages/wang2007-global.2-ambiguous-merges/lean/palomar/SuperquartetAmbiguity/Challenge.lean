import Mathlib

/-! Draft statements for positive boxes and joint super-quartet branching. -/

noncomputable section

namespace SuperquartetAmbiguity

abbrev Row := Fin 3 → ℝ

structure Box where
  lower : Row
  upper : Row
  positive : ∀ i, 0 < lower i
  ordered : ∀ i, lower i ≤ upper i

def InBox (b : Box) (L : Row) : Prop :=
  ∀ i, b.lower i ≤ L i ∧ L i ≤ b.upper i

def normalize (L : Row) : Row := fun i => L i / (∑ j, L j)

def Simplex (p : Row) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def RowPoly (b : Box) (p : Row) : Prop :=
  Simplex p ∧ ∀ i j, b.lower i * p j ≤ b.upper j * p i

def LiftedPoly (b : Box) (p : Row) : Prop :=
  Simplex p ∧ ∃ s : ℝ, 0 ≤ s ∧
    ∀ i, b.lower i * s ≤ p i ∧ p i ≤ b.upper i * s

def Corner (b : Box) (L : Row) : Prop :=
  ∀ i, L i = b.lower i ∨ L i = b.upper i

def weighted (c L : Row) : ℝ := ∑ i, c i * normalize L i

variable {Q E : Type*} [DecidableEq Q] [LinearOrder E]

/-- A row of the score matrix is represented by its resolution indicators.
    In a legal state, each pair receives one indicator per containing quartet. -/
structure Stage (Q E : Type*) where
  keys : Finset Q
  candidates : Finset E
  coefficient : E → Q → Row
  chosen : E

def score (s : Stage Q E) (p : Q → Row) (e : E) : ℝ :=
  ∑ q ∈ s.keys, ∑ i, s.coefficient e q i * p q i

def IsWinner (s : Stage Q E) (p : Q → Row) : Prop :=
  s.chosen ∈ s.candidates ∧
    ∀ e ∈ s.candidates, e ≠ s.chosen →
      if e < s.chosen then score s p e < score s p s.chosen
      else score s p e ≤ score s p s.chosen

def Program (boxes : Q → Box) (keys : Finset Q) (history : List (Stage Q E)) : Prop :=
  ∃ p : Q → Row, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ q ∈ keys, RowPoly (boxes q) (p q)) ∧
    ∀ s ∈ history, s.chosen ∈ s.candidates ∧
      ∀ e ∈ s.candidates, e ≠ s.chosen →
        (if e < s.chosen then δ else 0) ≤ score s p s.chosen - score s p e

def Realized (boxes : Q → Box) (history : List (Stage Q E)) : Prop :=
  ∃ L : Q → Row, (∀ q, InBox (boxes q) (L q)) ∧
    ∀ s ∈ history, IsWinner s (fun q => normalize (L q))

end SuperquartetAmbiguity
