import Covarion.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Subsets of pendant leaves with dyadic lengths realize every required
Vandermonde power in the static finite rate-law corollary. -/
namespace Covarion
open scoped BigOperators

def wordValue : {q : ℕ} → (Fin q → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w => (if w 0 then 1 else 0) + 2 * wordValue (Fin.tail w)

theorem wordValue_eq_sum {q : ℕ} (w : Fin q → Bool) :
    wordValue w = ∑ i : Fin q, if w i then 2 ^ i.val else 0 := by
  induction q with
  | zero => simp [wordValue]
  | succ q ih =>
    rw [wordValue, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases h : w i.succ <;> simp [Fin.tail, h, pow_succ, Nat.mul_comm]

theorem realize_exponent (q n : ℕ) (bound : n < 2 ^ q) :
    ∃ w : Fin q → Bool, wordValue w = n := by
  induction q generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using bound
    exact ⟨Fin.elim0, hn.symm⟩
  | succ q ih =>
    rw [pow_succ] at bound
    obtain ⟨w, hw⟩ := ih (n / 2) (by omega)
    refine ⟨Fin.cons (decide (n % 2 = 1)) w, ?_⟩
    simp [wordValue, Fin.tail_cons, hw]
    split <;> omega

/-- Word tests on a fiber, after division by the known nonzero contrast
factors. The nodes may contain 1 (a zero-rate atom). -/
theorem dyadic_view_kernel {c q : ℕ} (bound : c ≤ 2 ^ q)
    (node : Fin c → ℝ) (distinct : Function.Injective node) (v : Fin c → ℝ)
    (obs : ∀ w : Fin q → Bool, (∑ j, v j * node j ^ wordValue w) = 0) :
    v = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
  intro i
  obtain ⟨w, hw⟩ := realize_exponent q i.val (lt_of_lt_of_le i.isLt bound)
  simpa only [hw] using obs w

end Covarion
