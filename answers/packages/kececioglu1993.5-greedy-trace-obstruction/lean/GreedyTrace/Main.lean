module

public import GreedyTrace.Termination

@[expose] public section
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

theorem quantitative_obstruction (n : ℕ) (hn : 10 ≤ n) :
    (∃ q : ℤ, GreedyRun n (initial n) q) ∧
    (∀ q : ℤ, ControlledRun n (initial n) q → q ≤ 72 * (n : ℤ)) ∧
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  obtain ⟨q,hq⟩ := greedy_exists n (suffix n 1) (by simp [suffix])
  have hm := (suffix_minimum (show 0 + 10 ≤ n by omega) (singletonColumn 0)).mpr rfl
  rw [← singleton_after n 0] at hq
  exact ⟨⟨_, GreedyRun.step _ _ _ hm hq⟩, fun _ h => controlled_bound h, clique_alignment_lower n⟩

theorem ratio_certificate {n : ℕ} {q : ℤ}
    (hrun : ControlledRun n (initial n) q) :
    q * (n.choose 2 : ℤ) ≤ 72 * alignmentScore (cliqueAlignment n) := by
  have hq := controlled_bound hrun
  have hf := clique_alignment_lower n
  have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ (n.choose 2 : ℤ) by positivity)
  unfold cliqueLowerBound at hf
  nlinarith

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
