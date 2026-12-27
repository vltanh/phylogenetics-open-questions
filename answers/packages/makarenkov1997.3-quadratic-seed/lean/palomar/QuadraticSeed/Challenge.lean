import Mathlib

open scoped BigOperators

namespace QuadraticSeedChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

def placementLoss (m previous anchor a pendant : ℝ) : ℝ :=
  (a + pendant - anchor)^2 + (m - a + pendant - previous)^2

def placement (m previous anchor : ℝ) : ℝ × ℝ :=
  (max 0 (min m ((m + anchor - previous) / 2)), max 0 ((anchor + previous - m) / 2))

def placementFeasible (m : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2

theorem clipped_insertion (m previous anchor : ℝ) (hm : 0 ≤ m) :
    let best := placement m previous anchor
    placementFeasible m best ∧
      ∀ p : ℝ × ℝ, placementFeasible m p →
        placementLoss m previous anchor best.1 best.2 ≤
          placementLoss m previous anchor p.1 p.2 ∧
        (placementLoss m previous anchor best.1 best.2 =
          placementLoss m previous anchor p.1 p.2 ↔ p = best) := by
  sorry

def sharedDepth (height : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  (height u + height v - d u v) / 2

def anchorTriangle (height : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (u v : ℕ) : Prop :=
  |height u - height v| ≤ d u v ∧ d u v ≤ height u + height v

theorem anchor_triangle_placement
    (height : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (u v : ℕ)
    (hu : 0 ≤ height u) (hv : 0 ≤ height v)
    (htriangle : anchorTriangle height d u v) :
    placement (height u) (d u v) (height v) =
      (sharedDepth height d u v, height v - sharedDepth height d u v) ∧
      (placement (height u) (d u v) (height v)).1 +
        (placement (height u) (d u v) (height v)).2 = height v := by
  sorry

def sharedAfterInserting (oldShared attachDepth : ℝ) : ℝ :=
  min oldShared attachDepth

def extendShared (start : ℝ) (nextDepths : List ℝ) : ℝ :=
  nextDepths.foldl sharedAfterInserting start

noncomputable def minList (xs : List ℝ) : ℝ :=
  sInf (↑xs.toFinset : Set ℝ)

theorem path_minimum (first : ℝ) (later : List ℝ) :
    extendShared first later = minList (first :: later) := by
  sorry

-- A cut is represented by its oriented edge index, or equivalently its last label.
def offset {m : ℕ} (i cut : Fin m) : ℕ :=
  (cut.val + m - i.val) % m

def advance {m : ℕ} (i : Fin m) (q : ℕ) : Fin m :=
  ⟨(i.val + q) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def prefers {m : ℕ} (weight : Fin m → Fin m → ℝ) (v : Fin m → ℕ)
    (current a b : Fin m) : Prop :=
  weight current b < weight current a ∨
    (weight current b = weight current a ∧ v a < v b)

def validAt {m : ℕ} (betterThanSuccessor : ℕ → Prop) (i cut : Fin m) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ offset i cut → ¬ betterThanSuccessor q

def legalCut {m : ℕ} (weight : Fin m → Fin m → ℝ) (v : Fin m → ℕ)
    (cut : Fin m) : Prop :=
  ∀ i : Fin m,
    validAt (fun q => prefers weight v i (advance i q) (advance i 1)) i cut

theorem first_better_interval {m : ℕ} (i cut : Fin m) (betterThanSuccessor : ℕ → Prop)
    (q : ℕ) (hq : 2 ≤ q) (hm : q < m) (hbetter : betterThanSuccessor q)
    (hfirst : ∀ t : ℕ, 2 ≤ t → t < q → ¬ betterThanSuccessor t) :
    ¬ validAt betterThanSuccessor i cut ↔ q ≤ offset i cut := by
  sorry

def clockwiseArc {m : ℕ} (i j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun cut => offset i cut < offset i j

def arcMinimum {m : ℕ} (edge : Fin m → ℝ) (arc : Finset (Fin m)) : ℝ :=
  sInf (↑(arc.image edge) : Set ℝ)

def cutPosition {m : ℕ} (cut vertex : Fin m) : ℕ :=
  offset (advance cut 1) vertex

def pathEdgesAfterCut {m : ℕ} (i j cut : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun e =>
    min (cutPosition cut i) (cutPosition cut j) ≤ cutPosition cut e ∧
      cutPosition cut e < max (cutPosition cut i) (cutPosition cut j)

def squaredResidualByCut {m : ℕ} (edge : Fin m → ℝ) (observed : ℝ)
    (i j cut : Fin m) : ℝ :=
  4 * (observed - arcMinimum edge (pathEdgesAfterCut i j cut)) ^ 2

theorem two_arc_score {m : ℕ} (edge : Fin m → ℝ) (observed : ℝ)
    (i j cut : Fin m) (hij : i ≠ j) :
    squaredResidualByCut edge observed i j cut =
      (if cut ∈ clockwiseArc i j then 4 * (observed - arcMinimum edge (clockwiseArc j i)) ^ 2
       else 4 * (observed - arcMinimum edge (clockwiseArc i j)) ^ 2) := by
  sorry

def updateEndpoint (pos atIndex : ℕ) (x : ℝ) : ℝ :=
  if pos = atIndex then x else 0

def lineDelta (start stop atIndex : ℕ) (x : ℝ) : ℝ :=
  updateEndpoint start atIndex x - updateEndpoint stop atIndex x

def circularDelta {m : ℕ} (start : Fin m) (length atIndex : ℕ) (x : ℝ) : ℝ :=
  let stop := start.val + length
  if stop ≤ m then lineDelta start.val stop atIndex x
  else lineDelta start.val m atIndex x + lineDelta 0 (stop - m) atIndex x

theorem circular_prefix_sum {m : ℕ} (start cut : Fin m) (length : ℕ)
    (hlength : length < m) (x : ℝ) :
    (∑ p ∈ Finset.range (cut.val + 1), circularDelta start length p x) =
      if offset start cut < length then x else 0 := by
  sorry

def eligibleCut {m : ℕ} (weight : Fin m → Fin m → ℝ) (v : Fin m → ℕ)
    (anchorEdge : Fin m → Prop) (cut : Fin m) : Prop :=
  legalCut weight v cut ∧ ∀ e : Fin m, e ≠ cut → anchorEdge e

noncomputable def candidateScores {m : ℕ} (baseline : ℝ)
    (scores : Bool → Fin m → ℝ) (eligible : Bool → Fin m → Prop) : Finset ℝ :=
  insert baseline ((Finset.univ.filter fun p : Bool × Fin m => eligible p.1 p.2).image
    fun p => scores p.1 p.2)

theorem exact_candidate_minimum {m : ℕ} (baseline : ℝ)
    (scores : Bool → Fin m → ℝ) (eligible : Bool → Fin m → Prop) :
    ∃ best ∈ candidateScores baseline scores eligible,
      best ≤ baseline ∧ ∀ b c, eligible b c → best ≤ scores b c := by
  sorry

end

end QuadraticSeedChallenge
