import LocalF84.Defs

open scoped BigOperators
open LocalF84

namespace LocalF84Challenge

theorem f84_reversible (m : Model) (rate time : ℝ) (a b : Base) :
    m.pi a * f84 m rate time a b = m.pi b * f84 m rate time b a := by
  sorry

theorem local_sem_bound {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (m : Model) (patterns : S → Pattern V) (move : Move V) (time : Fin 4 → ℝ)
    (hOld : ∀ e ∈ before move, 0 < e.time)
    (hNew : ∀ e ∈ after move time, 0 < e.time) :
    delta m patterns move time ≤
      logFit m patterns (after move time) - logFit m patterns (before move) := by
  sorry

theorem independent_edge_maximization
    (score : Fin 4 → ℝ → ℝ) (grid : Set ℝ) (chosen : Fin 4 → ℝ)
    (best : ∀ i, chosen i ∈ grid ∧ ∀ t ∈ grid, score i t ≤ score i (chosen i))
    (other : Fin 4 → ℝ) (valid : ∀ i, other i ∈ grid) (oldScore : ℝ) :
    (∑ i, score i (other i)) - oldScore ≤ (∑ i, score i (chosen i)) - oldScore := by
  exact sub_le_sub_right (Finset.sum_le_sum (fun i _ => (best i).2 (other i) (valid i))) _

theorem posterior_path
    (joint : Base → Base → Base → ℝ) (cond : Base → Base → ℝ)
    (markov : ∀ a b c, joint a b c = (∑ k, joint a b k) * cond b c)
    (a c : Base) :
    (∑ b, joint a b c) = ∑ b, (∑ k, joint a b k) * cond b c := by
  exact Finset.sum_congr rfl (fun b _ => markov a b c)

theorem bounded_binary_walk (r : ℕ) (count : ℕ → ℕ)
    (atRoots : count 0 ≤ 2) (branches : ∀ d, count (d + 1) ≤ 2 * count d) :
    (∑ d ∈ Finset.range (r + 1), count d) ≤ 2 ^ (r + 2) - 2 := by
  sorry

theorem certified_continuous_gain
    (score lower : Fin 4 → ℝ → ℝ) (t0 t1 B h eps old upperOld L : ℝ)
    (grid : Finset ℝ)
    (cover : ∀ t ∈ Set.Icc t0 t1, ∃ g ∈ grid, g ∈ Set.Icc t0 t1 ∧ |t - g| ≤ h)
    (bound : ∀ i s t, s ∈ Set.Icc t0 t1 → t ∈ Set.Icc t0 t1 →
      |score i s - score i t| ≤ B * |s - t|)
    (hB : 0 ≤ B)
    (bracket : ∀ i g, g ∈ grid → lower i g ≤ score i g ∧ score i g ≤ lower i g + eps)
    (oldBracket : old ≤ upperOld ∧ upperOld ≤ old + 4 * eps)
    (winner : ∀ g : Fin 4 → ℝ, (∀ i, g i ∈ grid) →
      (∑ i, lower i (g i)) - upperOld ≤ L)
    (candidate : Fin 4 → ℝ) (valid : ∀ i, candidate i ∈ Set.Icc t0 t1) :
    (∑ i, score i (candidate i)) - old ≤ L + 8 * eps + 4 * B * h := by
  sorry

theorem strict_guard {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (m : Model) (patterns : S → Pattern V) (move : Move V) (time : Fin 4 → ℝ)
    (hOld : ∀ e ∈ before move, 0 < e.time)
    (hNew : ∀ e ∈ after move time, 0 < e.time)
    (L : ℝ) (positive : 0 < L) (lower : L ≤ delta m patterns move time) :
    logFit m patterns (before move) < logFit m patterns (after move time) := by
  have guarantee := local_sem_bound m patterns move time hOld hNew
  linarith

end LocalF84Challenge
