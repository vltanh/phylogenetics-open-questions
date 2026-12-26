module
public import Mathlib
@[expose] public noncomputable section

open scoped BigOperators ENNReal NNReal

namespace LocationMetric

variable {α : Type} [DecidableEq α]

abbrev Column (α : Type) := Option α × Option α
abbrev Prices (α : Type) := Option α → Option α → ℝ≥0
abbrev Spacing := ℕ → ℝ≥0

def IsAlignment (x y : List α) (columns : List (Column α)) : Prop :=
  columns.filterMap Prod.fst = x ∧
  columns.filterMap Prod.snd = y ∧
  ∀ column ∈ columns, column ≠ (none, none)

def costFrom (prices : Prices α) (spacing : Spacing) :
    ℕ → List (Column α) → ℝ≥0
  | _, [] => 0
  | run, column :: tail =>
      if column.1 = column.2 then costFrom prices spacing (run + 1) tail
      else prices column.1 column.2 + spacing run + costFrom prices spacing 0 tail

def cost (prices : Prices α) (spacing : Spacing) (columns : List (Column α)) : ℝ≥0 :=
  costFrom prices spacing 0 columns

noncomputable def distance (prices : Prices α) (spacing : Spacing) (x y : List α) : ℝ≥0∞ :=
  sInf {weight | ∃ columns, IsAlignment x y columns ∧ weight = (cost prices spacing columns : ℝ≥0∞)}

def PriceMetric (prices : Prices α) : Prop :=
  (∀ a b, prices a b = 0 ↔ a = b) ∧
  (∀ a b, prices a b = prices b a) ∧
  (∀ a b c, prices a c ≤ prices a b + prices b c)

def ShiftedSubadditive (spacing : Spacing) : Prop :=
  ∀ a b : ℕ, spacing (a + b + 1) ≤ spacing a + spacing b

def UniformIndels (prices : Prices α) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧
    (∀ a, prices (some a) none = c) ∧
    (∀ a b, a ≠ b → c ≤ prices (some a) (some b))

def IsFiniteMetric (D : List α → List α → ℝ≥0∞) : Prop :=
  (∀ x y, D x y ≠ ⊤) ∧
  (∀ x y, D x y = 0 ↔ x = y) ∧
  (∀ x y, D x y = D y x) ∧
  (∀ x y z, D x z ≤ D x y + D y z)

/-- Waiting law for a finite mixture of geometric distributions on ℕ. -/
noncomputable def geometricMass {k : ℕ} (w p : Fin k → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin k, w i * p i * (1 - p i) ^ r

noncomputable def geometricSpacing {k : ℕ} (w p : Fin k → ℝ) : Spacing :=
  fun r => Real.toNNReal (-Real.log (geometricMass w p r))

def unitPrice (a b : Option Bool) : ℝ≥0 := if a = b then 0 else 1

def nonmonotoneSpacing (r : ℕ) : ℝ≥0 := if r = 0 then 2 else 0

def EndsWithEdit (columns : List (Column α)) : Prop :=
  ∃ prior column, columns = prior ++ [column] ∧ column.1 ≠ column.2

def MatchingSuffix (x y : List α) (i j r : ℕ) : Prop :=
  r ≤ min i j ∧ ((x.take i).drop (i - r)) = ((y.take j).drop (j - r))

noncomputable def editEnding (prices : Prices α) (spacing : Spacing)
    (x y : List α) (i j : ℕ) : ℝ≥0∞ :=
  if i = 0 ∧ j = 0 then 0 else
    sInf {weight | ∃ columns, IsAlignment (x.take i) (y.take j) columns ∧
      EndsWithEdit columns ∧ weight = (cost prices spacing columns : ℝ≥0∞)}

def Consumes (x : List α) (before after : ℕ) : Option α → Prop
  | none => after = before
  | some a => after = before + 1 ∧ x[before]? = some a

def EditEdge (x y : List α) (p q i j : ℕ) (a b : Option α) : Prop :=
  Consumes x p i a ∧ Consumes y q j b ∧ a ≠ b

noncomputable def suffixMinimum (prices : Prices α) (spacing : Spacing)
    (x y : List α) (slope : ℝ≥0) (i j : ℕ) : ℝ≥0∞ :=
  sInf {weight | ∃ r : ℕ, MatchingSuffix x y i j r ∧
    weight = editEnding prices spacing x y (i - r) (j - r) + ((slope * r : ℝ≥0) : ℝ≥0∞)}

end LocationMetric
