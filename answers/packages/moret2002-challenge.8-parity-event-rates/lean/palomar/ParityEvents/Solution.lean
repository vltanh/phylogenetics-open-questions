module

public import ParityEvents.Main

@[expose] public section

namespace ParityEventsChallenge

open ParityEvents
open scoped BigOperators

/-- The move table for the anchored signed order in the model section. -/
theorem observation_flip (m : ℕ) (w : List Signed) (e : Event)
    (hlen : w.length = m) (hdistinct : (w.map Prod.fst).Nodup) (h : Valid m e) :
    BitDifference (Observe w) (Observe (Apply w e)) = FlipVector e := by
  exact ParityEventsProof.observation_flip m w e hlen hdistinct h

/-- Lemma 1: the parity matrix is invertible, with an explicit column separation. -/
theorem full_rank (m : ℕ) (hm : 2 ≤ m) :
    MatrixP m 0 0 = MatrixP m 0 2 ∧ 0 < MatrixP m 0 0 ∧
    MatrixP m 0 1 = 0 ∧ MatrixP m 1 1 = MatrixP m 2 1 ∧
    (∀ k, 0 < MatrixP m 1 k) ∧
    RowGap m 0 - RowGap m 2 =
      (4 : ℝ) / (((m-1) * (m+1).choose 2 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range m, ((m-1-4*j : ℕ) : ℝ) ∧
    0 < RowGap m 0 - RowGap m 2 ∧
    (MatrixP m).det ≠ 0 := by
  exact ParityEventsProof.full_rank m hm

/-- Theorem 2: the log correlation of independent edge increments gives a path sum. -/
theorem additive_parities (m : ℕ) (hm : 2 ≤ m) (j : Fin 3) (path : List Rates)
    (h : ∀ theta ∈ path, ∀ k, 0 ≤ theta k) :
    0 < PathCorrelation m j path ∧
    - Real.log (PathCorrelation m j path) / 2 =
      (path.map (fun theta => EdgeLengths m theta j)).sum := by
  exact ParityEventsProof.additive_parities m hm j path h

/-- The explicit inversion of the three edge summaries in Theorem 2. -/
theorem recover_counts (m : ℕ) (hm : 2 ≤ m) (theta : Rates) :
    Recover m (EdgeLengths m theta) = theta := by
  exact ParityEventsProof.recover_counts m hm theta

/-- Theorem 3: deterministic error propagation once the path distances are close. -/
theorem count_error (m : ℕ) (hm : 2 ≤ m) (theta approx : Rates) (eps B : ℝ)
    (heps : 0 ≤ eps)
    (happrox : ∀ j, |approx j - EdgeLengths m theta j| ≤ 2*eps)
    (hbound : ∀ k, ∑ j : Fin 3, |((MatrixP m)⁻¹) k j| ≤ B) :
    ∀ k, |Recover m approx k - theta k| ≤ 2*B*eps := by
  exact ParityEventsProof.count_error m hm theta approx eps B heps happrox hbound

/-- Theorem 4: row-gap separation is of exact order one over the marker count. -/
theorem separation_order :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m : ℕ, 2 ≤ m →
      a / (m : ℝ) ≤ RowGap m 0 - RowGap m 2 ∧
      RowGap m 0 - RowGap m 2 ≤ b / (m : ℝ) := by
  exact ParityEventsProof.separation_order

/-- Theorem 4: the largest absolute row sum of the inverse is of order m. -/
theorem inverse_conditioning :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m : ℕ, 2 ≤ m →
      (∃ k : Fin 3, a * (m : ℝ) ≤ ∑ j : Fin 3, |((MatrixP m)⁻¹) k j|) ∧
      (∀ k : Fin 3, ∑ j : Fin 3, |((MatrixP m)⁻¹) k j| ≤ b * (m : ℝ)) := by
  exact ParityEventsProof.inverse_conditioning

end ParityEventsChallenge
