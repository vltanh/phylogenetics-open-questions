import Mathlib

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

def rowLimits {n rows : ℕ} (p : Problem n rows) (i : Fin rows) : List (Option ℕ) :=
  (((List.range (n + 1)).foldl (fun (acc : Option ℕ × List (Option ℕ)) r =>
    let current := advanceRow p i r (r + 2) acc.1
    (current, current :: acc.2)) (none, [])).2).reverse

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

def optimalCut {n rows : ℕ} (p : Problem n rows) : Cut :=
  (((combinedLimits p).zipIdx).foldl
    (fun (acc : (ℕ × ℕ) × Cut) (limit, right) =>
      match limit with
      | none => acc
      | some cap =>
        if right < p.rightFloor.val then acc
        else
          let leftState := advanceBestLeft p cap (n + 2) acc.1.1 acc.1.2
          let candidate : Cut := ⟨leftState.2, right⟩
          (leftState, if outranks p candidate acc.2 then candidate else acc.2))
    ((0, 0), ⟨0, n⟩)).2

def upperRank {k : ℕ} (scores : Fin k → ℚ) (i : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun j => scores i ≤ scores j)).card

open MeasureTheory in
/-- Invariance of the whole joint score law under relabeling alignments. -/
def Exchangeable {k : ℕ} (μ : Measure (Fin k → ℚ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (event : Set (Fin k → ℚ)),
    μ ((fun scores i => scores (π i)) ⁻¹' event) = μ event

end TerminalTrim

namespace TerminalTrimChallenge

open TerminalTrim

theorem row_limit_characterization {n rows : ℕ} (p : Problem n rows)
    (i : Fin rows) (r : Fin (n + 1)) (l : ℕ) :
    (∃ cap, (rowLimits p i)[r.val]? = some (some cap) ∧ l ≤ cap) ↔
      l ≤ r.val ∧ countPrefix p i l + p.minimum i ≤ countPrefix p i r.val := by
  sorry

theorem cut_is_optimal {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (hLeftCost : 0 ≤ p.leftCost) (hRightCost : 0 ≤ p.rightCost) :
    feasible p (optimalCut p) ∧
      ∀ c, feasible p c → c = optimalCut p ∨ preferred p (optimalCut p) c := by
  sorry

theorem optimal_cut_earns_each_charge {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (hLeftCost : 0 ≤ p.leftCost) (hRightCost : 0 ≤ p.rightCost) :
    ((optimalCut p).left > 0 → 0 < leftGain p (optimalCut p).left) ∧
      ((optimalCut p).right < n → 0 < rightGain p (optimalCut p).right) := by
  sorry

theorem upper_rank_count {k : ℕ} (scores : Fin k → ℚ) (h : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter (fun i => upperRank scores i ≤ h)).card ≤ h := by
  sorry

open MeasureTheory in
theorem calibrated_global_null {k : ℕ} (μ : Measure (Fin k → ℚ))
    [IsProbabilityMeasure μ] (hExchangeable : Exchangeable μ) (target : Fin k)
    (h : ℕ) :
    μ {scores | upperRank scores target ≤ h} ≤ ENNReal.ofReal ((h : ℝ) / (k : ℝ)) := by
  sorry

end TerminalTrimChallenge
