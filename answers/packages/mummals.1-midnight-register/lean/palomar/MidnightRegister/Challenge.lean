import MidnightRegister.Model

open MidnightRegister
open scoped BigOperators

namespace MidnightRegisterChallenge

theorem reference_size_and_capacity {r m k : ℕ} (j : Fin k) :
    (reference (r := r) m j).card = m * (r.choose 2) ∧
      admissible m k (reference (r := r) m j) := by
  sorry

theorem register_disjoint {r m k : ℕ} (i j : Fin k) (h : i ≠ j) :
    Disjoint (reference (r := r) m i) (reference (r := r) m j) := by
  sorry

theorem capacity_identity {r m k : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    gamma r m k = 1 + (((r - 2) * (k - 1) : ℕ) : ℚ) / (3 * (m : ℚ)) := by
  sorry

theorem posterior_envelope {r m k : ℕ} (hr : 2 ≤ r) (hm : 0 < m) (j : Fin k)
    (p : Fin k → ℚ) (hp : ∀ i, 0 ≤ p i)
    (unit : (∑ i : Fin k, p i) = 1) (argmax : ∀ i, p i ≤ p j)
    (P : Prediction r) (legal : admissible m k P) :
    posteriorRecall m p (reference (r := r) m j) = p j ∧
      posteriorRecall m p P ≤ min 1 (gamma r m k * p j) := by
  sorry

theorem two_row_map {m k : ℕ} (hm : 0 < m) (j : Fin k)
    (p : Fin k → ℚ) (hp : ∀ i, 0 ≤ p i)
    (unit : (∑ i : Fin k, p i) = 1) (argmax : ∀ i, p i ≤ p j) :
    posteriorRecall m p (reference (r := 2) m j) = p j ∧
      ∀ P : Prediction 2, admissible m k P → posteriorRecall m p P ≤ p j := by
  sorry

theorem saturated_low_identity {a r k : ℕ}
    (ha : 1 ≤ a) (hr : 2 ≤ r) (hk : 2 ≤ k) (p : Fin a → ℚ)
    (hp : ∀ x, 0 ≤ p x) (unit : (∑ x : Fin a, p x) = 1)
    (nontrivial : (∑ x : Fin a, (p x)^2) < 3 / 20) :
    ∃ threshold : ℕ, ∀ m ≥ threshold, ∃ x : Observation a r m k,
      (∀ j, lowIdentity x j) ∧
        0 < (∏ i : Fin r, ∏ z : Fin (rowLength m k i.val), p (x i z)) := by
  sorry

theorem saturated_uniform_register {r m k : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hk : 2 ≤ k) (P : Prediction r) (legal : admissible m k P) :
    posteriorRecall m (fun _ : Fin k => 1 / (k : ℚ)) P ≤ gamma r m k / (k : ℚ) := by
  sorry

theorem refresh_column_moment {a r : ℕ} (ha : 2 ≤ a)
    (ε : ℚ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    (∑ x : Column a r, (columnLaw ε x)^2 / columnNull a r) = secondMoment a r ε := by
  sorry

theorem refresh_joint_moment {a r m k : ℕ} (ha : 2 ≤ a)
    (j : Fin k) (ε : ℚ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    (∑ x : Observation a r m k, (likelihood ε x j)^2 / allNull a r m k) =
      (secondMoment a r ε)^m := by
  sorry

theorem finite_signal_bound {a r m k : ℕ}
    (ha : 2 ≤ a) (hr : 2 ≤ r) (hm : 0 < m) (hk : 2 ≤ k)
    (ε δ : ℚ) (hε : 0 ≤ ε ∧ ε ≤ 1) (hδ : 0 ≤ δ)
    (distance : (secondMoment a r ε)^m - 1 ≤ 4 * δ^2)
    (propose : Observation a r m k → Prediction r) (legal : ∀ x, admissible m k (propose x)) :
    jointMean ε (fun x j => «recall» m (propose x) j) ≤
      min 1 (gamma r m k / (k : ℚ) + δ) := by
  sorry

theorem finite_low_identity_bound {a r m k : ℕ}
    (ha : 2 ≤ a) (hr : 2 ≤ r) (hm : 0 < m) (hk : 2 ≤ k)
    (ε δ : ℚ) (hε : 0 ≤ ε ∧ ε ≤ 1) (hδ : 0 ≤ δ)
    (distance : (secondMoment a r ε)^m - 1 ≤ 4 * δ^2)
    (positiveMass : failureBound a r m ε < 1)
    (propose : Observation a r m k → Prediction r) (legal : ∀ x, admissible m k (propose x)) :
    conditionalRecall ε propose ≤
      min 1 ((gamma r m k / (k : ℚ) + δ) / (1 - failureBound a r m ε)) := by
  sorry

theorem two_row_likelihood {a m k : ℕ} (ha : 2 ≤ a)
    (x : Observation a 2 m k) (j : Fin k) (ε : ℚ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    likelihood ε x j / allNull a 2 m k =
      (1 + ((a : ℚ) - 1) * ε^2)^(alignedEqualities x j 0 1) *
      (1 - ε^2)^(m - alignedEqualities x j 0 1) := by
  sorry

end MidnightRegisterChallenge
