module
public import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge.
Coordinates in the proofs are one based. Executable coordinates are zero based.
Chains are stored in reverse order, with their final endpoint at the head. -/

-- BEGIN SHARED DEFINITIONS
@[expose] public noncomputable section

open scoped Classical

namespace SparseConsensus

abbrev Point := ℕ × ℕ

def Before (p q : Point) : Prop := p.1 < q.1 ∧ p.2 < q.2

def InBox (I J : ℕ) (p : Point) : Prop := p.1 ≤ I ∧ p.2 ≤ J

def PositiveCoordinates (E : Finset Point) : Prop :=
  ∀ p ∈ E, 0 < p.1 ∧ 0 < p.2

def maxList : List ℚ → ℚ
  | [] => 0
  | x :: xs => max x (maxList xs)

def predecessors (E : Finset Point) (p : Point) : Finset Point :=
  E.filter (fun q => Before q p)

def predLabels (E : Finset Point) (f : Point → ℚ) (p : Point) : List ℚ :=
  (predecessors E p).attach.toList.map (fun q => f q.val)

def endpointScore (E : Finset Point) (w : Point → ℚ) (p : Point) : ℚ :=
  w p + maxList ((predecessors E p).attach.toList.map
    (fun q => endpointScore E w q.val))
termination_by p.1
decreasing_by
  have h : Before q.val p := (Finset.mem_filter.mp q.property).2
  exact h.1

def boxLabels (E : Finset Point) (f : Point → ℚ) (I J : ℕ) : List ℚ :=
  (E.filter (InBox I J)).toList.map f

def rectangleScore (E : Finset Point) (w : Point → ℚ) (I J : ℕ) : ℚ :=
  maxList (boxLabels E (endpointScore E w) I J)

inductive IsChain (E : Finset Point) : List Point → Prop
  | nil : IsChain E []
  | singleton {p : Point} : p ∈ E → IsChain E [p]
  | extend {p q : Point} {tail : List Point} :
      p ∈ E → Before q p → IsChain E (q :: tail) →
      IsChain E (p :: q :: tail)

def chainWeight (w : Point → ℚ) (l : List Point) : ℚ :=
  (l.map w).sum

def Admissible (E : Finset Point) (I J : ℕ) (l : List Point) : Prop :=
  IsChain E l ∧ ∀ p ∈ l, InBox I J p

def denseScore (E : Finset Point) (w : Point → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _, 0 => 0
  | I + 1, J + 1 =>
      max (denseScore E w I (J + 1))
        (max (denseScore E w (I + 1) J)
          (if (I + 1, J + 1) ∈ E then
            denseScore E w I J + w (I + 1, J + 1) else 0))
termination_by I J => I + J
decreasing_by all_goals omega

def Eligible (S : Set Point) (I J : ℕ) (p : Point) : Prop :=
  p ∈ S ∧ InBox I J p

def HasBoundary (S : Set Point) (I J : ℕ) : Prop :=
  ∃ p, Eligible S I J p ∧ p.2 = J

/-- `S` is the set of endpoint-score maximizers in a rectangle.
The first branch chooses the greatest row on the boundary column.
The second chooses the least row, breaking that tie by greatest column. -/
def Preferred (S : Set Point) (I J : ℕ) (p : Point) : Prop :=
  Eligible S I J p ∧
    (HasBoundary S I J →
      p.2 = J ∧ ∀ q, Eligible S I J q → q.2 = J → q.1 ≤ p.1) ∧
    (¬HasBoundary S I J →
      (∀ q, Eligible S I J q → p.1 ≤ q.1) ∧
      ∀ q, Eligible S I J q → q.1 = p.1 → q.2 ≤ p.2)

/-- Literal first-endpoint traversal of dense diagonal/up/left priority.
Here `S` contains exactly the endpoints attaining the current optimum.
The `up` guard says that the previous row retains that optimum. -/
inductive DenseFirst (S : Set Point) : ℕ → ℕ → Point → Prop
  | diagonal {I J : ℕ} : (I + 1, J + 1) ∈ S →
      DenseFirst S (I + 1) (J + 1) (I + 1, J + 1)
  | up {I J : ℕ} {p : Point} :
      (I + 1, J + 1) ∉ S →
      (∃ q, Eligible S I (J + 1) q) →
      DenseFirst S I (J + 1) p → DenseFirst S (I + 1) (J + 1) p
  | left {I J : ℕ} {p : Point} :
      (I + 1, J + 1) ∉ S →
      (¬∃ q, Eligible S I (J + 1) q) →
      DenseFirst S (I + 1) J p → DenseFirst S (I + 1) (J + 1) p

def Maximizers (E : Finset Point) (w : Point → ℚ) (I J : ℕ) : Set Point :=
  {p | p ∈ E ∧ endpointScore E w p = rectangleScore E w I J}

inductive DenseTrace (E : Finset Point) (w : Point → ℚ) :
    ℕ → ℕ → List Point → Prop
  | empty {I J : ℕ} : rectangleScore E w I J = 0 → DenseTrace E w I J []
  | step {I J : ℕ} {p : Point} {tail : List Point} :
      0 < rectangleScore E w I J →
      DenseFirst (Maximizers E w I J) I J p →
      DenseTrace E w (p.1 - 1) (p.2 - 1) tail → DenseTrace E w I J (p :: tail)

inductive SparseTrace (E : Finset Point) (w : Point → ℚ) :
    ℕ → ℕ → List Point → Prop
  | empty {I J : ℕ} : rectangleScore E w I J = 0 → SparseTrace E w I J []
  | step {I J : ℕ} {p : Point} {tail : List Point} :
      0 < rectangleScore E w I J →
      Preferred (Maximizers E w I J) I J p →
      SparseTrace E w (p.1 - 1) (p.2 - 1) tail → SparseTrace E w I J (p :: tail)


/-- The extension at p includes any rounding applied to that candidate. -/
abbrev Extension := Point → ℚ → ℚ

def extendedDense (E : Finset Point) (step : Extension) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _, 0 => 0
  | I + 1, J + 1 =>
      max (extendedDense E step I (J + 1))
        (max (extendedDense E step (I + 1) J)
          (if (I + 1, J + 1) ∈ E then
            step (I + 1, J + 1) (extendedDense E step I J) else 0))
termination_by I J => I + J
decreasing_by all_goals omega

def extendedLabel (E : Finset Point) (step : Extension) (p : Point) : ℚ :=
  step p (maxList ((predecessors E p).attach.toList.map
    (fun q => extendedLabel E step q.val)))
termination_by p.1
decreasing_by
  have h : Before q.val p := (Finset.mem_filter.mp q.property).2
  exact h.1

def extendedBox (E : Finset Point) (step : Extension) (I J : ℕ) : ℚ :=
  maxList (boxLabels E (extendedLabel E step) I J)

def effectiveWeight (E : Finset Point) (step : Extension) (p : Point) : ℚ :=
  let x := extendedDense E step (p.1 - 1) (p.2 - 1)
  step p x - x

def numericTrace (E : Finset Point) (step : Extension) : ℕ → ℕ → List Point
  | 0, _ => []
  | _, 0 => []
  | I + 1, J + 1 =>
      if extendedDense E step (I + 1) (J + 1) = 0 then []
      else if (I + 1, J + 1) ∈ E ∧
          step (I + 1, J + 1) (extendedDense E step I J) =
            extendedDense E step (I + 1) (J + 1) then
        (I + 1, J + 1) :: numericTrace E step I J
      else if extendedDense E step I (J + 1) = extendedDense E step (I + 1) (J + 1) then
        numericTrace E step I (J + 1)
      else numericTrace E step (I + 1) J
termination_by I J => I + J
decreasing_by all_goals omega

inductive ExtendedTrace (E : Finset Point) (step : Extension) :
    ℕ → ℕ → List Point → Prop
  | empty {I J : ℕ} : extendedBox E step I J = 0 → ExtendedTrace E step I J []
  | take {I J : ℕ} {p : Point} {tail : List Point} :
      0 < extendedBox E step I J →
      Preferred {q | q ∈ E ∧ extendedLabel E step q = extendedBox E step I J} I J p →
      ExtendedTrace E step (p.1 - 1) (p.2 - 1) tail → ExtendedTrace E step I J (p :: tail)

def foldedScore (step : Extension) : List Point → ℚ
  | [] => 0
  | p :: l => step p (foldedScore step l)

end SparseConsensus

end
-- END SHARED DEFINITIONS

public section
open scoped Classical

namespace SparseConsensusChallenge

open SparseConsensus

theorem chain_weight_le_endpoint {E : Finset Point} {w : Point → ℚ}
    {l : List Point} (h : IsChain E l) :
    ∀ p tail, l = p :: tail → chainWeight w l ≤ endpointScore E w p := by
  sorry

theorem endpoint_attained (E : Finset Point) (w : Point → ℚ) (p : Point)
    (hp : p ∈ E) :
    ∃ tail, IsChain E (p :: tail) ∧ chainWeight w (p :: tail) = endpointScore E w p := by
  sorry

theorem rectangle_optimal (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ chainWeight w l = v}
      (rectangleScore E w I J) := by
  sorry

theorem sparse_dense_value (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    rectangleScore E w I J = denseScore E w I J := by
  sorry

theorem dense_first_iff_preferred (S : Set Point)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) (I J : ℕ) (p : Point) :
    DenseFirst S I J p ↔ Preferred S I J p := by
  sorry

theorem preferred_unique {S : Set Point} {I J : ℕ} {p q : Point}
    (hp : Preferred S I J p) (hq : Preferred S I J q) : p = q := by
  sorry

theorem diagonal_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    (I + 1, J + 1) ∈ Maximizers E w (I + 1) (J + 1) ↔
      (I + 1, J + 1) ∈ E ∧
        denseScore E w I J + w (I + 1, J + 1) =
          denseScore E w (I + 1) (J + 1) := by
  sorry

theorem up_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ)
    (hv : 0 < denseScore E w (I + 1) (J + 1)) :
    (∃ p, Eligible (Maximizers E w (I + 1) (J + 1)) I (J + 1) p) ↔
      denseScore E w I (J + 1) = denseScore E w (I + 1) (J + 1) := by
  sorry

theorem sparse_trace_iff_dense (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) (l : List Point) :
    SparseTrace E w I J l ↔ DenseTrace E w I J l := by
  sorry

theorem sparse_trace_unique {E : Finset Point} {w : Point → ℚ}
    {I J : ℕ} {l r : List Point}
    (hl : SparseTrace E w I J l) (hr : SparseTrace E w I J r) : l = r := by
  sorry

theorem sparse_trace_exists (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    ∃ l, SparseTrace E w I J l := by
  sorry

theorem sparse_trace_optimal {E : Finset Point} {w : Point → ℚ}
    (hpos : PositiveCoordinates E) {I J : ℕ} {l : List Point}
    (h : SparseTrace E w I J l) :
    Admissible E I J l ∧ chainWeight w l = rectangleScore E w I J := by
  sorry

theorem effective_dense (E : Finset Point) (step : Extension) (I J : ℕ) :
    denseScore E (effectiveWeight E step) I J = extendedDense E step I J := by
  sorry

theorem effective_endpoint (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (p : Point) :
    extendedLabel E step p = endpointScore E (effectiveWeight E step) p := by
  sorry

theorem extended_equal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    extendedBox E step I J = extendedDense E step I J := by
  sorry

theorem extended_diagonal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    (I + 1, J + 1) ∈ Maximizers E (effectiveWeight E step) (I + 1) (J + 1) ↔
      (I + 1, J + 1) ∈ E ∧ step (I + 1, J + 1) (extendedDense E step I J) =
        extendedDense E step (I + 1) (J + 1) := by
  sorry

theorem extended_up (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ)
    (hv : 0 < extendedDense E step (I + 1) (J + 1)) :
    (∃ p, Eligible (Maximizers E (effectiveWeight E step) (I + 1) (J + 1)) I (J + 1) p) ↔
      extendedDense E step I (J + 1) = extendedDense E step (I + 1) (J + 1) := by
  sorry

theorem extended_trace (E : Finset Point) (step : Extension) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) :
    ExtendedTrace E step I J l ↔ numericTrace E step I J = l := by
  sorry

theorem extended_attains (E : Finset Point) (step : Extension) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) (h : ExtendedTrace E step I J l) :
    Admissible E I J l ∧ foldedScore step l = extendedDense E step I J := by
  sorry

theorem extended_optimal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (hm : ∀ p ∈ E, Monotone (step p)) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ foldedScore step l = v}
      (extendedDense E step I J) := by
  sorry

theorem support_bound (alignments : Finset ℕ) (pairs : ℕ → Finset Point)
    (E : Finset Point) (n m : ℕ)
    (hc : E ⊆ alignments.biUnion pairs)
    (hr : ∀ i ∈ alignments, (pairs i).card ≤ n)
    (hs : ∀ i ∈ alignments, (pairs i).card ≤ m) :
    E.card ≤ ∑ i ∈ alignments, (pairs i).card ∧
    (∑ i ∈ alignments, (pairs i).card) ≤ alignments.card * min n m := by
  sorry

theorem trace_length (E : Finset Point) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) (h : Admissible E I J l) :
    l.length ≤ min I J := by
  sorry

theorem extension_regret (E : Finset Point) (step : Extension) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (ε : ℚ) (he : 0 ≤ ε)
    (herr : ∀ p ∈ E, |effectiveWeight E step p - w p| ≤ ε)
    (I J : ℕ) (l : List Point) (hl : ExtendedTrace E step I J l) :
    denseScore E w I J - chainWeight w l ≤
      2 * (min I J : ℕ) * ε := by
  sorry

end SparseConsensusChallenge
