import Mathlib

namespace SequenceRejection
open scoped ENNReal

def profileScore {alphabet : Type} {rows n : ℕ}
    (alignment : Fin rows → Fin n → Option alphabet) (weight : Fin rows → ℚ)
    (matrix : alphabet → alphabet → ℚ) (i : Fin rows) (j : Fin n) : Option ℚ :=
  (alignment i j).map fun residue =>
    (∑ k : Fin rows, if k = i then 0 else
      (alignment k j).elim 0 (fun other => weight k * matrix residue other)) /
    (∑ k : Fin rows, if k = i then 0 else weight k)

def lossStep (loss : ℚ) (score : Option ℚ) : ℚ :=
  score.elim 0 (fun value => max 0 (loss - value))

def forwardLoss (scores : List (Option ℚ)) : List ℚ :=
  ((scores.foldl (fun (acc : ℚ × List ℚ) score =>
    let loss := lossStep acc.1 score
    (loss, loss :: acc.2)) (0, [])).2).reverse

def rowSeverity (scores : List (Option ℚ)) : ℚ :=
  (forwardLoss scores).foldl max 0

def forwardMask (clearZeros : Bool) (scores : List (Option ℚ)) : List Bool :=
  ((scores.zip (forwardLoss scores)).reverse.foldl
    (fun (acc : Bool × List Bool) (score, loss) =>
      let negative := score.any (fun v => decide (v < 0))
      let zero := score.any (fun v => decide (v = 0))
      let mark := decide (0 < loss) && (acc.1 || negative || (!clearZeros && zero))
      (mark, mark :: acc.2)) (false, [])).2

def bothMasks (clearZeros : Bool) (scores : List (Option ℚ)) : List Bool :=
  (forwardMask clearZeros scores).zipWith (· && ·)
    (forwardMask clearZeros scores.reverse).reverse

def validSpan (scores : List (Option ℚ)) (a b : ℕ) : Bool :=
  decide (a < b ∧ b ≤ scores.length) && ((scores.drop a).take (b - a)).all Option.isSome

def spanLoss (scores : List (Option ℚ)) (a b : ℕ) : ℚ :=
  - (((scores.drop a).take (b - a)).map (fun score => score.getD 0)).sum

def component (mask : List Bool) (a b : ℕ) : Bool :=
  decide (a < b ∧ b ≤ mask.length) && ((mask.drop a).take (b - a)).all id &&
    (decide (a = 0) || !((mask[a - 1]?).getD false)) && !((mask[b]?).getD false)

def maxComponentLoss (clearZeros : Bool) (scores : List (Option ℚ)) : ℚ :=
  let mask := bothMasks clearZeros scores
  (List.range (scores.length + 1)).foldl (fun acc a =>
    (List.range (scores.length + 1)).foldl (fun acc' b =>
      if component mask a b then max acc' (spanLoss scores a b) else acc') acc) 0

def intLossStep (loss : ℕ) (score : Option ℤ) : ℕ :=
  score.elim 0 (fun value => ((loss : ℤ) - value).toNat)

abbrev Kernel (d : ℕ) := Fin d → List (Fin d × Option ℤ × ℚ)

def validModel {d : ℕ} (initial : Fin d → ℚ) (kernels : List (Kernel d)) : Prop :=
  (∀ h, 0 ≤ initial h) ∧ (∑ h, initial h) = 1 ∧
  ∀ kernel ∈ kernels, ∀ h,
    (∀ transition ∈ kernel h, 0 ≤ transition.2.2) ∧
    ((kernel h).map (fun transition => transition.2.2)).sum = 1

def possibleRows {d : ℕ} : List (Kernel d) → Fin d → List (List (Option ℤ) × ℚ)
  | [], _ => [([], 1)]
  | kernel :: rest, origin =>
    (kernel origin).flatMap fun (target, score, mass) =>
      (possibleRows rest target).map fun (tail, p) => (score :: tail, mass * p)

def bruteTail {d : ℕ} (initial : Fin d → ℚ) (kernels : List (Kernel d)) (H : ℕ) : ℚ :=
  ∑ h, initial h * ((possibleRows kernels h).map (fun (row, p) =>
    if (H : ℚ) ≤ rowSeverity (row.map (fun score => score.map (fun z => (z : ℚ)))) then p
    else 0)).sum

def startMass {d : ℕ} (H : ℕ) (initial : Fin d → ℚ) :
    Fin d → Fin H → ℚ :=
  fun h loss => if loss.val = 0 then initial h else 0

def nextMass {d H : ℕ} (kernel : Kernel d) (mass : Fin d → Fin H → ℚ)
    (h : Fin d) (loss : Fin H) : ℚ :=
  ∑ previous, ∑ before,
    ((kernel previous).map (fun (target, score, p) =>
      if target = h ∧ intLossStep before.val score = loss.val then mass previous before * p
      else 0)).sum

def absorptionTail {d : ℕ}
    (initial : Fin d → ℚ) (kernels : List (Kernel d)) (H : ℕ) : ℚ :=
  let endMass := kernels.foldl (fun mass kernel => nextMass kernel mass) (startMass H initial)
  1 - ∑ h, ∑ loss, endMass h loss

def upperBound {d : ℕ} (kernels : List (Kernel d)) : ℕ :=
  (kernels.map (fun kernel =>
    (List.finRange d).foldl (fun bound h =>
      (kernel h).foldl (fun b (_, score, _) => max b (intLossStep 0 score)) bound) 0)).sum

def selectedCutoff {d : ℕ} (initial : Fin d → ℚ) (kernels : List (Kernel d)) (α : ℚ) : ℕ :=
  (((List.range (upperBound kernels + 1)).map (· + 1)).find?
    (fun H => decide (absorptionTail initial kernels H ≤ α))).getD (upperBound kernels + 1)

end SequenceRejection

namespace SequenceRejectionChallenge

open SequenceRejection
open scoped ENNReal

theorem strongest_component_eq_stream (clearZeros : Bool) (scores : List (Option ℚ)) :
    maxComponentLoss clearZeros scores = rowSeverity scores := by
  sorry

theorem shortest_max_loss_is_component (clearZeros : Bool) (scores : List (Option ℚ))
    (a b : ℕ) (hSpan : validSpan scores a b = true)
    (hPositive : 0 < spanLoss scores a b)
    (hMax : spanLoss scores a b = rowSeverity scores)
    (hShortest : ∀ a' b', validSpan scores a' b' = true →
      spanLoss scores a' b' = rowSeverity scores → b - a ≤ b' - a') :
    component (bothMasks clearZeros scores) a b = true := by
  sorry

theorem absorption_tail_exact {d : ℕ} (initial : Fin d → ℚ) (kernels : List (Kernel d))
    (hModel : validModel initial kernels) (H : ℕ) (hH : 0 < H) :
    absorptionTail initial kernels H = bruteTail initial kernels H := by
  sorry

theorem smallest_calibrated_cutoff {d : ℕ} (initial : Fin d → ℚ)
    (kernels : List (Kernel d)) (hModel : validModel initial kernels) (α : ℚ) (hα : 0 ≤ α) :
    let cutoff := selectedCutoff initial kernels α
    0 < cutoff ∧ bruteTail initial kernels cutoff ≤ α ∧
      ∀ H, 0 < H → H < cutoff → α < bruteTail initial kernels H := by
  sorry

theorem finite_context_mixture_bound {contexts : ℕ} (mass nullTail : Fin contexts → ℚ) (α : ℚ)
    (hMass : ∀ i, 0 ≤ mass i) (hTotal : ∑ i, mass i = 1)
    (hBound : ∀ i, nullTail i ≤ α) :
    ∑ i, mass i * nullTail i ≤ α := by
  sorry

open MeasureTheory in
theorem database_false_exclusion {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {rows : ℕ} (drop : Fin rows → Set Ω)
    («protected» : Finset (Fin rows)) (budget : Fin rows → ℝ≥0∞)
    (hBound : ∀ i ∈ «protected», μ (drop i) ≤ budget i) :
    μ (⋃ i ∈ «protected», drop i) ≤ ∑ i ∈ «protected», budget i := by
  sorry

end SequenceRejectionChallenge
