module

public import TandemCost.Results

/-! Draft wrappers for the six Challenge targets. -/
public section

namespace TandemCostChallenge

open TandemCost

variable {α : Type*} [DecidableEq α]

/-- Lemma 1, first assertion. Run reduction preserves any cost bound. -/
theorem run_preserves_budget (δ : List α → List α → ℕ)
    (S : List (List α)) (m K : ℕ)
    (hzero : ∀ u : List α, u.length = m → δ u u = 0)
    (htri : ∀ u v w : List α, u.length = m → v.length = m → w.length = m →
      δ u w ≤ δ u v + δ v w) :
    Feasible δ S m K ↔ Feasible δ (runReduction S) m K := by
  exact TandemCost.run_preserves_budget δ S m K hzero htri

/-- Lemma 1, second assertion. A low-score history has few surviving runs. -/
theorem run_count_bound (δ : List α → List α → ℕ)
    (S : List (List α)) (m K : ℕ)
    (hsymm : ∀ u v : List α, u.length = m → v.length = m → δ u v = δ v u)
    (htri : ∀ u v w : List α, u.length = m → v.length = m → w.length = m →
      δ u w ≤ δ u v + δ v w)
    (hsep : ∀ u v : List α, u.length = m → v.length = m → u ≠ v → 1 ≤ δ u v)
    (h : Feasible δ S m K) :
    (runReduction S).length ≤ 2 * K + 1 := by
  exact TandemCost.run_count_bound δ S m K hsymm htri hsep h

/-- Lemma 2. A score bound is attained by an edge-compatible profile exactly when it holds
for the minimum sum of unit-cost pair alignments on the fixed labeled tree. -/
theorem glue_alignments (T : History α) (K : ℕ) :
    historyCost editDistance T ≤ K ↔
      ∃ A : List (Column α), Profile T A ∧ profileCost T A ≤ K := by
  exact TandemCost.glue_alignments T K

/-- Lemma 3. All profiles below the budget have a bounded prefix difference. -/
theorem profile_in_band (T : History α) (A : List (Column α)) (K : ℕ)
    (h : profileCost T A ≤ K) :
    InBand T A K := by
  exact TandemCost.profile_in_band T A K h

/-- Theorem 4, edit form. The reduced banded search is exact at the original budget. -/
theorem banded_search_exact (S : List (List α)) (m K : ℕ) :
    Feasible editDistance S m K ↔
      (runReduction S).length ≤ 2 * K + 1 ∧
      ∃ (T : History α) (A : List (Column α)),
        Fits (runReduction S) m T ∧ Profile T A ∧ profileCost T A ≤ K ∧ InBand T A K := by
  exact TandemCost.banded_search_exact S m K

/-- Theorem 4, Hamming form. The compressed shapes and coordinatewise costs suffice. -/
theorem hamming_search_exact (S : List (List α)) (m K : ℕ) :
    Feasible hamming S m K ↔
      (runReduction S).length ≤ 2 * K + 1 ∧ Feasible hamming (runReduction S) m K := by
  exact TandemCost.hamming_search_exact S m K

end TandemCostChallenge
