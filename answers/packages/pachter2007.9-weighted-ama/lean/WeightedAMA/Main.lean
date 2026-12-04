import Mathlib

/-! Draft statements for weighted alignment metric accuracy on increasing matchings. -/

noncomputable section

namespace WeightedAMA

-- BEGIN SHARED DEFINITIONS

abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Matching (n m : ℕ) := Finset (Edge n m)
abbrev Node (n m : ℕ) := Sum (Fin n) (Fin m)

structure Weights (n m : ℕ) where
  left : Fin n → ℝ
  right : Fin m → ℝ
  matchWeight : Edge n m → ℝ

variable {n m : ℕ}

def Valid (A : Matching n m) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f →
    (e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2)

def leftGap (A : Matching n m) (i : Fin n) : Prop := ∀ j, (i,j) ∉ A
def rightGap (A : Matching n m) (j : Fin m) : Prop := ∀ i, (i,j) ∉ A

def bitDiff (a b : Prop) : ℝ := by
  classical
  exact if a ↔ b then 0 else 1

def bit (a : Prop) : ℝ := by
  classical
  exact if a then 1 else 0

def distance (W : Weights n m) (A B : Matching n m) : ℝ :=
  ((∑ e, W.matchWeight e * bitDiff (e ∈ A) (e ∈ B)) +
   (∑ i, W.left i * bitDiff (leftGap A i) (leftGap B i)) +
   (∑ j, W.right j * bitDiff (rightGap A j) (rightGap B j))) / 2

def agreement (W : Weights n m) (A B : Matching n m) : ℝ :=
  (∑ e, W.matchWeight e * bit (e ∈ A ∧ e ∈ B)) +
  (∑ i, W.left i * bit (leftGap A i ∧ leftGap B i)) +
  (∑ j, W.right j * bit (rightGap A j ∧ rightGap B j))

def mass (W : Weights n m) (A : Matching n m) : ℝ := agreement W A A

def Nonnegative (W : Weights n m) : Prop :=
  (∀ i, 0 ≤ W.left i) ∧ (∀ j, 0 ≤ W.right j) ∧ (∀ e, 0 ≤ W.matchWeight e)

def PseudometricOn (W : Weights n m) : Prop :=
  (∀ A, Valid A → distance W A A = 0) ∧
  (∀ A B, Valid A → Valid B → distance W A B = distance W B A) ∧
  (∀ A B, Valid A → Valid B → 0 ≤ distance W A B) ∧
  (∀ A B C, Valid A → Valid B → Valid C →
    distance W A C ≤ distance W A B + distance W B C)

def MetricOn (W : Weights n m) : Prop :=
  PseudometricOn W ∧ ∀ A B, Valid A → Valid B → A ≠ B → 0 < distance W A B

def endpointWeight (W : Weights n m) : Node n m → ℝ :=
  Sum.elim W.left W.right

def edgeBetween : Node n m → Node n m → Option (Edge n m)
  | .inl i, .inr j => some (i,j)
  | .inr j, .inl i => some (i,j)
  | _, _ => none

def beforeOnSide : Node n m → Node n m → Prop
  | .inl i, .inl j => i < j
  | .inr i, .inr j => i < j
  | _, _ => True

def PathEdges (p : List (Node n m)) : List (Option (Edge n m)) :=
  p.zipWith edgeBetween p.tail

def IncreasingPath (p : List (Node n m)) : Prop :=
  2 ≤ p.length ∧ p.Pairwise beforeOnSide ∧ ∀ e ∈ PathEdges p, e.isSome = true

def pathCost (W : Weights n m) (p : List (Node n m)) : ℝ :=
  (p.head?.map (endpointWeight W)).getD 0 +
    ((p.getLast?).map (endpointWeight W)).getD 0 +
    (((PathEdges p).filterMap id).map W.matchWeight).sum

def endingCost (W : Weights n m) (a b : Node n m) : Set ℝ :=
  {c | ∃ p : List (Node n m), IncreasingPath p ∧ p.reverse.take 2 = [b,a] ∧
    c = pathCost W p - endpointWeight W b}

def SpokeMetric {A : Type*} (spoke : A → ℝ) : Prop :=
  (∀ i, 0 ≤ spoke i) ∧ (∀ i j, i ≠ j → 0 < spoke i + spoke j)

def EndpointAdditive (W : Weights n m) : Prop :=
  ∀ e, W.matchWeight e = W.left e.1 + W.right e.2

def rowMarginals (states : Finset (Matching n m)) (p : Matching n m → ℝ) :
    (Edge n m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) :=
  (fun e => ∑ A ∈ states, p A * bit (e ∈ A),
   fun i => ∑ A ∈ states, p A * bit (leftGap A i),
   fun j => ∑ A ∈ states, p A * bit (rightGap A j))

def gains (W : Weights n m)
    (marginals : (Edge n m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ))
    (A : Matching n m) : ℝ :=
  ∑ e ∈ A, W.matchWeight e * (2 * marginals.1 e - 1)
    - W.left e.1 * (2 * marginals.2.1 e.1 - 1)
    - W.right e.2 * (2 * marginals.2.2 e.2 - 1)

def risk (W : Weights n m) (states : Finset (Matching n m))
    (p : Matching n m → ℝ) (A : Matching n m) : ℝ :=
  ∑ B ∈ states, p B * distance W A B

-- END SHARED DEFINITIONS

theorem signed_pseudometric_iff (W : Weights n m) (leftSize : 2 ≤ n) (rightSize : 2 ≤ m) :
    PseudometricOn W ↔ Nonnegative W := by
  sorry

theorem singleton_left_metric_iff {m : ℕ} (W : Weights 1 m) (rightSize : 2 ≤ m) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.left 0)
      (fun j => W.matchWeight (0,j) + W.right j)) := by
  sorry

theorem singleton_right_metric_iff {n : ℕ} (W : Weights n 1) (leftSize : 2 ≤ n) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.right 0)
      (fun i => W.matchWeight (i,0) + W.left i)) := by
  sorry

theorem metric_one_one (W : Weights 1 1) :
    MetricOn W ↔ 0 < W.left 0 + W.right 0 + W.matchWeight (0,0) := by
  sorry

theorem separation_by_ordered_path (W : Weights n m) (weights : Nonnegative W)
    (leftSize : 0 < n) (rightSize : 0 < m) :
    ∃ p : List (Node n m), IncreasingPath p ∧
      (∀ q, IncreasingPath q → pathCost W p ≤ pathCost W q) ∧
      (∀ A B, Valid A → Valid B → A ≠ B → pathCost W p / 2 ≤ distance W A B) ∧
      ∃ A B, Valid A ∧ Valid B ∧ A ≠ B ∧ pathCost W p / 2 = distance W A B := by
  sorry

theorem left_ending_cost_recurrence (W : Weights n m) (i : Fin n) (j : Fin m) :
    endingCost W (.inr j) (.inl i) =
      {W.right j + W.matchWeight (i,j)} ∪
      {c | ∃ k : Fin n, k < i ∧
        ∃ previous ∈ endingCost W (.inl k) (.inr j), c = previous + W.matchWeight (i,j)} := by
  sorry

theorem right_ending_cost_recurrence (W : Weights n m) (i : Fin n) (j : Fin m) :
    endingCost W (.inl i) (.inr j) =
      {W.left i + W.matchWeight (i,j)} ∪
      {c | ∃ k : Fin m, k < j ∧
        ∃ previous ∈ endingCost W (.inr k) (.inl i), c = previous + W.matchWeight (i,j)} := by
  sorry

theorem metric_pos_of_all_paths (W : Weights n m) (weights : Nonnegative W) :
    MetricOn W ↔ ∀ p, IncreasingPath p → 0 < pathCost W p := by
  sorry

theorem agreement_constant_iff (W : Weights n m) :
    (∃ C : ℝ, ∀ A B, Valid A → Valid B → agreement W A B = C - distance W A B) ↔
      EndpointAdditive W := by
  sorry

theorem additive_separation (W : Weights n m) (weights : Nonnegative W)
    (additive : EndpointAdditive W) (i₀ : Fin n) (j₀ : Fin m)
    (leftLeast : ∀ i, W.left i₀ ≤ W.left i)
    (rightLeast : ∀ j, W.right j₀ ≤ W.right j) :
    (∀ A B, Valid A → Valid B → A ≠ B → W.left i₀ + W.right j₀ ≤ distance W A B) ∧
    distance W ∅ {(i₀,j₀)} = W.left i₀ + W.right j₀ := by
  sorry

theorem posterior_risk_order (W : Weights n m) (states : Finset (Matching n m))
    (p : Matching n m → ℝ) (normalized : (∑ B ∈ states, p B) = 1)
    (A B : Matching n m) (aValid : Valid A) (bValid : Valid B) :
    risk W states p A ≤ risk W states p B ↔
      gains W (rowMarginals states p) B ≤ gains W (rowMarginals states p) A := by
  sorry

theorem increasing_matching_last_step (A : Matching (n+1) (m+1)) (isValid : Valid A) :
    leftGap A (Fin.last n) ∨ rightGap A (Fin.last m) ∨ (Fin.last n, Fin.last m) ∈ A := by
  sorry

end WeightedAMA
