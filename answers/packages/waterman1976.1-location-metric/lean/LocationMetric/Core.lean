import Mathlib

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

/-- Theorem 1, including both cancellation arguments. -/
theorem spacing_metric (prices : Prices α) (spacing : Spacing)
    (hprice : PriceMetric prices) (hmono : Monotone spacing)
    (hcancel : ShiftedSubadditive spacing ∨ UniformIndels prices) :
    IsFiniteMetric (distance prices spacing) := by
  sorry

/-- Waiting law for a finite mixture of geometric distributions on ℕ. -/
noncomputable def geometricMass {k : ℕ} (w p : Fin k → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin k, w i * p i * (1 - p i) ^ r

noncomputable def geometricSpacing {k : ℕ} (w p : Fin k → ℝ) : Spacing :=
  fun r => Real.toNNReal (-Real.log (geometricMass w p r))

/-- Corollary 2, including the shifted inequality for the restricted mixture. -/
theorem geometric_spacing {k : ℕ} (w p : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin k, w i) = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    Monotone (geometricSpacing w p) ∧
      ((∀ i, p i ≤ 1 / 2) → ShiftedSubadditive (geometricSpacing w p)) := by
  sorry

def unitPrice (a b : Option Bool) : ℝ≥0 := if a = b then 0 else 1

def nonmonotoneSpacing (r : ℕ) : ℝ≥0 := if r = 0 then 2 else 0

/-- Proposition 3, with false and true representing A and B. -/
theorem location_example :
    distance unitPrice (fun r => 2 + r) [false, false] [true, false] = 3 ∧
    distance unitPrice (fun r => 2 + r) [false, false] [false, true] = 4 ∧
    distance unitPrice nonmonotoneSpacing [] [false, false] = 6 ∧
    distance unitPrice nonmonotoneSpacing [] [false] = 3 ∧
    distance unitPrice nonmonotoneSpacing [false] [false, false] = 1 := by
  sorry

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

/-- Theorem 4, last-edit recurrence. -/
theorem edit_recurrence (prices : Prices α) (spacing : Spacing)
    (x y : List α) (i j : ℕ) (hi : i ≤ x.length) (hj : j ≤ y.length)
    (hstart : (i, j) ≠ (0, 0)) :
    editEnding prices spacing x y i j =
      sInf {weight | ∃ (p q r : ℕ) (a b : Option α),
        EditEdge x y p q i j a b ∧ MatchingSuffix x y p q r ∧
        weight = (prices a b : ℝ≥0∞) +
          editEnding prices spacing x y (p - r) (q - r) + (spacing r : ℝ≥0∞)} := by
  sorry

/-- Theorem 4, free trailing matching run. -/
theorem terminal_recurrence (prices : Prices α) (spacing : Spacing) (x y : List α) :
    distance prices spacing x y =
      sInf {weight | ∃ r : ℕ, MatchingSuffix x y x.length y.length r ∧
        weight = editEnding prices spacing x y (x.length - r) (y.length - r)} := by
  sorry

noncomputable def suffixMinimum (prices : Prices α) (spacing : Spacing)
    (x y : List α) (slope : ℝ≥0) (i j : ℕ) : ℝ≥0∞ :=
  sInf {weight | ∃ r : ℕ, MatchingSuffix x y i j r ∧
    weight = editEnding prices spacing x y (i - r) (j - r) + ((slope * r : ℝ≥0) : ℝ≥0∞)}

/-- The H and F prefix-table update in Theorem 4. Use slope zero for F. -/
theorem suffix_update (prices : Prices α) (spacing : Spacing) (x y : List α)
    (slope : ℝ≥0) (i j : ℕ) (hi : i + 1 ≤ x.length) (hj : j + 1 ≤ y.length) :
    suffixMinimum prices spacing x y slope (i + 1) (j + 1) =
      if x[i]? = y[j]? then
        min (editEnding prices spacing x y (i + 1) (j + 1))
          (suffixMinimum prices spacing x y slope i j + (slope : ℝ≥0∞))
      else editEnding prices spacing x y (i + 1) (j + 1) := by
  sorry

/-- The inner minimum in Theorem 4 for affine spacing. -/
theorem affine_inner_minimum (prices : Prices α) (x y : List α)
    (intercept slope : ℝ≥0) (i j : ℕ) :
    (sInf {weight : ℝ≥0∞ | ∃ r : ℕ, MatchingSuffix x y i j r ∧
      weight = editEnding prices (fun n => intercept + slope * n) x y (i - r) (j - r) +
        ((intercept + slope * r : ℝ≥0) : ℝ≥0∞)}) =
      (intercept : ℝ≥0∞) + suffixMinimum prices (fun n => intercept + slope * n) x y slope i j := by
  sorry

end LocationMetric
