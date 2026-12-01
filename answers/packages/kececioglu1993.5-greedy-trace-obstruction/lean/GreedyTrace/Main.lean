import GreedyTrace.Termination

namespace GreedyTrace

theorem bounded_matching_weights {n i : ℕ} (hi : i < n) :
    (n : ℤ) ≤ matchWeight n i ∧ matchWeight n i ≤ 4 * (n : ℤ) := by
  have hlow := weight_lower n i
  exact ⟨by omega, weight_upper hi⟩

lemma choose_two_ge_pred (n : ℕ) : n - 1 ≤ n.choose 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    omega

/- Theorem 1 of the paper.  The state machine counts literal clique and
   matching edges gained by legal columns.  A controlled run follows the
   minimum-loss rule on the forced prefix and is arbitrary afterwards. -/
theorem quantitative_obstruction (n : ℕ) (hn : 10 ≤ n) :
    (∃ q : ℤ, GreedyRun n (initial n) q) ∧
    (∀ q : ℤ, ControlledRun n (initial n) q → q ≤ 72 * (n : ℤ)) ∧
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  exact ⟨initial_greedy_exists n, fun _ h => controlled_bound h, clique_alignment_lower n⟩

/- A division-free form of ALG/OPT ≤ 72 / choose(n,2).  The displayed
   comparison uses one explicit feasible alignment, hence also any optimum. -/
theorem ratio_certificate {n : ℕ} {q : ℤ}
    (hrun : ControlledRun n (initial n) q) :
    q * (n.choose 2 : ℤ) ≤ 72 * alignmentScore (cliqueAlignment n) := by
  have hq := controlled_bound hrun
  have hf := clique_alignment_lower n
  have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ (n.choose 2 : ℤ) by positivity)
  unfold cliqueLowerBound at hf
  nlinarith

/- Every prescribed approximation factor fails on a concrete member of the
   family.  The existence assertion prevents a vacuous universal run claim. -/
theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, 10 ≤ n ∧ (∃ q : ℤ, GreedyRun n (initial n) q) ∧
      ∀ q : ℤ, ControlledRun n (initial n) q →
        (K : ℤ) * q < alignmentScore (cliqueAlignment n) := by
  let n : ℕ := 72 * K + 11
  have hn : 10 ≤ n := by dsimp [n]; omega
  refine ⟨n, hn, initial_greedy_exists n, ?_⟩
  intro q hrun
  have hq := controlled_bound hrun
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ (K : ℤ) by positivity)
  have hcNat := choose_two_ge_pred n
  have hc : (n : ℤ) - 1 ≤ (n.choose 2 : ℤ) := by
    have hc' : ((n - 1 : ℕ) : ℤ) ≤ (n.choose 2 : ℤ) := by exact_mod_cast hcNat
    omega
  have hnZ : (n : ℤ) = 72 * (K : ℤ) + 11 := by simp [n]
  have hpos : 0 < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
  have hprod := mul_le_mul_of_nonneg_left hc hpos.le
  have hf := clique_alignment_lower n
  unfold cliqueLowerBound at hf
  nlinarith

end GreedyTrace
