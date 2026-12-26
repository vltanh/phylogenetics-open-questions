module

public import Mathlib

@[expose] public section

namespace TerminalTrim

/-- Rational leave-one-out profile, with supplied weights and zero gap entries. -/
def profileScore {alphabet : Type} {rows n : ℕ}
    (alignment : Fin rows → Fin n → Option alphabet) (weights : Fin rows → ℚ)
    (matrix : alphabet → alphabet → ℚ) (i : Fin rows) (j : Fin n) : Option ℚ :=
  (alignment i j).map fun residue =>
    (∑ k : Fin rows, if k = i then 0 else
      (alignment k j).elim 0 (fun other => weights k * matrix residue other)) /
    (∑ k : Fin rows, if k = i then 0 else weights k)

/-- An absent row residue resets the historical score scan. -/
def forwardRaw (scores : List (Option ℚ)) : List ℚ :=
  ((scores.foldl (fun (acc : ℚ × List ℚ) score =>
    let current := score.elim 0 (fun value => min 0 (acc.1 + value))
    (current, current :: acc.2)) (0, [])).2).reverse

/-- Clear nonnegative entries at the trailing end of each negative run. -/
def forwardMarks (scores : List (Option ℚ)) : List Bool :=
  (((scores.zip (forwardRaw scores)).reverse).foldl
    (fun (acc : Bool × List Bool) (score, total) =>
      let marked := decide (total < 0) &&
        (acc.1 || score.any (fun value => decide (value < 0)))
      (marked, marked :: acc.2)) (false, [])).2

def lowScoringMarks (scores : List (Option ℚ)) : List Bool :=
  (forwardMarks scores).zipWith (· && ·) (forwardMarks scores.reverse).reverse

/-- Gain on a shared alignment column, with gaps excluded at aggregation. -/
def columnGain {rows : ℕ} (weight : Fin rows → ℚ) (threshold : ℚ)
    (occupied marked : Fin rows → Bool) : ℚ :=
  ∑ i, if occupied i then weight i * ((if marked i then 1 else 0) - threshold) else 0

/-- The core of a row-mode problem uses occupied residue coordinates. -/
def rowGain (threshold : ℚ) (marked : Bool) : ℚ :=
  (if marked then 1 else 0) - threshold

structure Problem (n rows : ℕ) where
  gain : Fin n → ℚ
  occupied : Fin rows → Fin n → Bool
  minimum : Fin rows → ℕ
  leftCap : Fin (n + 1)
  rightFloor : Fin (n + 1)
  leftCost : ℚ
  rightCost : ℚ

structure Cut where
  left : ℕ
  right : ℕ
  deriving DecidableEq

def countPrefix {n rows : ℕ} (p : Problem n rows) (i : Fin rows) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < r ∧ p.occupied i j = true)).card

def gainPrefix {n rows : ℕ} (p : Problem n rows) (r : ℕ) : ℚ :=
  ∑ j : Fin n, if j.val < r then p.gain j else 0

def leftGain {n rows : ℕ} (p : Problem n rows) (l : ℕ) : ℚ :=
  gainPrefix p l - (if l = 0 then 0 else p.leftCost)

def rightGain {n rows : ℕ} (p : Problem n rows) (r : ℕ) : ℚ :=
  gainPrefix p n - gainPrefix p r - (if r = n then 0 else p.rightCost)

def value {n rows : ℕ} (p : Problem n rows) (c : Cut) : ℚ :=
  leftGain p c.left + rightGain p c.right

def feasible {n rows : ℕ} (p : Problem n rows) (c : Cut) : Prop :=
  c.left ≤ c.right ∧ c.right ≤ n ∧ c.left ≤ p.leftCap.val ∧
    p.rightFloor.val ≤ c.right ∧
    ∀ i, countPrefix p i c.left + p.minimum i ≤ countPrefix p i c.right

def preferred {n rows : ℕ} (p : Problem n rows) (a b : Cut) : Prop :=
  value p b < value p a ∨
    (value p b = value p a ∧ b.right - b.left < a.right - a.left) ∨
    (value p b = value p a ∧ b.right - b.left = a.right - a.left ∧ a.left < b.left)

def outranks {n rows : ℕ} (p : Problem n rows) (a b : Cut) : Bool :=
  decide (value p b < value p a) ||
    (decide (value p b = value p a) && decide (b.right - b.left < a.right - a.left)) ||
    (decide (value p b = value p a) &&
      decide (b.right - b.left = a.right - a.left) && decide (a.left < b.left))

def nextLeft : Option ℕ → ℕ
  | none => 0
  | some left => left + 1

/-- Advance one monotone occupancy pointer. Prefix values in the reference
implementation are precomputed arrays. -/
def advanceRow {n rows : ℕ} (p : Problem n rows) (i : Fin rows) (r : ℕ) :
    ℕ → Option ℕ → Option ℕ
  | 0, old => old
  | fuel + 1, old =>
    let l := nextLeft old
    if l ≤ r ∧ countPrefix p i l + p.minimum i ≤ countPrefix p i r then
      advanceRow p i r fuel (some l)
    else old

def rowScan {n rows : ℕ} (p : Problem n rows) (i : Fin rows) (r : ℕ) :
    ℕ → Option ℕ → List (Option ℕ)
  | 0, _ => []
  | fuel + 1, old =>
    let current := advanceRow p i r (r + 2) old
    current :: rowScan p i (r + 1) fuel current

def rowLimits {n rows : ℕ} (p : Problem n rows) (i : Fin rows) : List (Option ℕ) :=
  rowScan p i 0 (n + 1) none

def minLimit : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (min a b)
  | _, _ => none

def combinedLimits {n rows : ℕ} (p : Problem n rows) : List (Option ℕ) :=
  (List.finRange rows).foldl
    (fun limits i => limits.zipWith minLimit (rowLimits p i))
    ((List.range (n + 1)).map (fun r => some (min r p.leftCap.val)))

/-- Incorporate the newly feasible left boundaries in increasing order. -/
def advanceBestLeft {n rows : ℕ} (p : Problem n rows) (limit : ℕ) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, next, best => (next, best)
  | fuel + 1, next, best =>
    if next ≤ limit then
      let newBest := if leftGain p best < leftGain p next then next else best
      advanceBestLeft p limit fuel (next + 1) newBest
    else (next, best)

def considerRight {n rows : ℕ} (p : Problem n rows) (right : ℕ) (limit : Option ℕ)
    (leftState : ℕ × ℕ) (best : Cut) : (ℕ × ℕ) × Cut :=
  match limit with
  | none => (leftState, best)
  | some cap =>
    if right < p.rightFloor.val then (leftState, best)
    else
      let state := advanceBestLeft p cap (n + 2) leftState.1 leftState.2
      let candidate : Cut := ⟨state.2, right⟩
      (state, if outranks p candidate best then candidate else best)

def scanRight {n rows : ℕ} (p : Problem n rows) :
    List (Option ℕ) → ℕ → (ℕ × ℕ) → Cut → Cut
  | [], _, _, best => best
  | cap :: limits, right, state, best =>
    let step := considerRight p right cap state best
    scanRight p limits (right+1) step.1 step.2

def optimalCut {n rows : ℕ} (p : Problem n rows) : Cut :=
  scanRight p (combinedLimits p) 0 (0, 0) ⟨0, n⟩

def upperRank {k : ℕ} (scores : Fin k → ℚ) (i : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun j => scores i ≤ scores j)).card

open MeasureTheory in
/-- Invariance of the whole joint score law under relabeling alignments. -/
def Exchangeable {k : ℕ} (μ : Measure (Fin k → ℚ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (event : Set (Fin k → ℚ)),
    μ ((fun scores i => scores (π i)) ⁻¹' event) = μ event

end TerminalTrim
