module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace CappedGap

open scoped BigOperators

/-- A column of an induced pairwise alignment. -/
inductive Column where
  | letters
  | leftGap
  | rightGap
  deriving DecidableEq

/-- Deleting double spaces leaves the positions used to price gap runs. -/
def project {α β : Type} (cols : List (Option α × Option β)) : List Column :=
  cols.filterMap fun col =>
    match col with
    | (none, none) => none
    | (some _, some _) => some .letters
    | (none, some _) => some .leftGap
    | (some _, none) => some .rightGap

/-- A nonempty run contributes its length. -/
def closeRun (len : ℕ) : List ℕ := if len = 0 then [] else [len]

/-- Scan the projected columns with the side and length of the active gap run. -/
def gapRunsFrom (side : Column) (len : ℕ) : List Column → List ℕ
  | [] => closeRun len
  | .letters :: tail => closeRun len ++ gapRunsFrom .letters 0 tail
  | col :: tail =>
    if col = side then gapRunsFrom col (len + 1) tail
    else closeRun len ++ gapRunsFrom col 1 tail

/-- The lengths of all maximal one-sided gap runs. -/
def gapRuns (cols : List Column) : List ℕ := gapRunsFrom .letters 0 cols

/-- An induced pair score given its separately counted letter mismatches. -/
def pairCost (tariff : ℕ → ℚ) (mismatches : ℚ) (cols : List Column) : ℚ :=
  mismatches + ((gapRuns cols).map tariff).sum

/-- Sum over the induced pairwise alignments and their mismatch charges. -/
def spCost (tariff : ℕ → ℚ) (pairs : List (ℚ × List Column)) : ℚ :=
  (pairs.map fun pair => pairCost tariff pair.1 pair.2).sum

/-- The number of pairs in distinct classes, using the class size formula. -/
def crossClasses {ι : Type} [Fintype ι] (k : ℚ) (size : ι → ℚ) : ℚ :=
  ((2 * k) ^ 2 - ∑ i, (size i) ^ 2) / 2

end CappedGap
