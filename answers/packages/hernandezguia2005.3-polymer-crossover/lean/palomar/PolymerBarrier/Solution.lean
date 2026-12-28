import PolymerBarrier.Defs

set_option autoImplicit false

namespace PolymerBarrierChallenge

open PolymerBarrier

open scoped BigOperators

theorem exact_energies (n : ℕ) (hn : 0 < n) :
    energy n (initial n) = 10*n ∧ energy n (bad n) = 2*n ∧
    energy n (good n) = -5*(n : ℝ) ∧
    (∀ A, fits n A → energy n (good n) ≤ energy n A ∧
      (energy n A = energy n (good n) → A = good n)) := by
  sorry

theorem crossing (n : ℕ) {A B : PolymerBarrier.Alignment} (ha : 0 < alanine n A)
    (hb : 0 < tryptophan n B) {states : List PolymerBarrier.Alignment} (path : Route n A B states) :
    ∃ C ∈ states, alanine n C = 0 ∧ tryptophan n C = 0 ∧ energy n C = 18*n := by
  sorry

theorem every_route_height (n : ℕ) {A B : PolymerBarrier.Alignment} (ha : fits n A) (hb : fits n B) :
    Reach 3 n A B (18*n) := by
  sorry

theorem exact_depth (n : ℕ) (hn : 0 < n) :
    depth n (bad n) = 16*n ∧
    sSup {d | ∃ A, fits n A ∧ A ≠ good n ∧ d = depth n A} = 16*n := by
  sorry

theorem gap_interval (n : ℕ) (hn : 0 < n) {γ : ℝ} (g₀ : 5/3 < γ) (g₁ : γ < 25/6) :
    (∀ A, fits n A → cost γ n (good n) ≤ cost γ n A ∧
      (cost γ n A = cost γ n (good n) → A = good n)) ∧
    (∀ A states, 0 < tryptophan n A → Route n (initial n) A states →
      ∃ C ∈ states, cost γ n C ≥ 6*γ*n - 2*n*max 0 (2*γ-6)) := by
  sorry

theorem finite_cooling {S : Type} [Fintype S] (K : CoolingLaw S)
    (x : S) {u : ℝ} (above : K.energy x < u) (t : ℕ) :
    hitProb K x u t ≤ min 1
      (t * higherStates K u *
        Real.exp (-(K.β 0 * (u - K.energy x)))) := by
  sorry

theorem path_count (n : ℕ) : ((grid n).card : ℝ) ≤ (1 + Real.sqrt 2)^(6*n) := by
  sorry

theorem move_budget (n : ℕ) {states : List PolymerBarrier.Alignment}
    (path : Route n (initial n) (good n) states) :
    n ≤ states.length - 1 := by
  sorry

theorem edit_loss (n : ℕ) (r : ℝ) (hr : 1 ≤ r) {A : PolymerBarrier.Alignment}
    (fitsA : fits n A) (noWW : tryptophan n A = 0) :
    n / (2 + 4/r) ≤ historyDistance n r A (good n) := by
  sorry

theorem optimal_replication (a b n : ℕ) (hn : 0 < n) :
    replicateRows a n (merged a b n) ∧
    ∀ A : MultiAlignment (a+b), replicateRows a n A →
      sumPairs (merged a b n) ≤ sumPairs A := by
  sorry

theorem shared_residue_covariance {A : Type} [Fintype A] {n : ℕ} (P : SequenceLaw A)
    (E F : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1 < e.2) (hF : ∀ e ∈ F, e.1 < e.2) :
    cov P (pathScore P E) (pathScore P F) =
      variance₁ P * (∑ i : Fin n, (degree E i : ℝ) * degree F i) +
      variance₂ P * ((E ∩ F).card : ℝ) := by
  sorry

end PolymerBarrierChallenge
