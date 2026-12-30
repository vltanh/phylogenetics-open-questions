module

public import GreedyTrace.Cuts

@[expose] public section
namespace GreedyTrace

open Finset

private theorem interval_add_two (k r : ℕ) :
    Ico k (k + r + 2) = insert (k + r + 1) (insert (k + r) (Ico k (k + r))) := by
  calc
    Ico k (k + r + 2) = insert (k + r + 1) (Ico k (k + r + 1)) :=
      Nat.Ico_succ_right_eq_insert_Ico (by omega)
    _ = _ := congrArg (insert (k + r + 1)) (Nat.Ico_succ_right_eq_insert_Ico (by omega))

lemma early_interval_add_two (k r : ℕ) :
    (early (Ico k (k + r + 2))).card = (early (Ico k (k + r))).card + 1 := by
  rw [interval_add_two]
  have hnot₀ : k + r ∉ early (Ico k (k + r)) := by
    intro h
    exact (Nat.lt_irrefl _) ((mem_Ico.mp (early_subset _ h)).2)
  have hnot₁ : k + r + 1 ∉ early (Ico k (k + r)) := by
    intro h
    have hl := (mem_Ico.mp (early_subset _ h)).2
    omega
  by_cases h : (k + r) % 2 = 0
  · have h' : (k + r + 1) % 2 ≠ 0 := by omega
    simpa only [early, filter_insert, h, h', ite_true, ite_false] using card_insert_of_notMem hnot₀
  · have h' : (k + r + 1) % 2 = 0 := by omega
    simpa only [early, filter_insert, h, h', ite_true, ite_false] using card_insert_of_notMem hnot₁

lemma late_interval_add_two (k r : ℕ) :
    (late (Ico k (k + r + 2))).card = (late (Ico k (k + r))).card + 1 := by
  rw [interval_add_two]
  have hnot₀ : k + r ∉ late (Ico k (k + r)) := by
    intro h
    exact (Nat.lt_irrefl _) ((mem_Ico.mp (late_subset _ h)).2)
  have hnot₁ : k + r + 1 ∉ late (Ico k (k + r)) := by
    intro h
    have hl := (mem_Ico.mp (late_subset _ h)).2
    omega
  by_cases h : (k + r) % 2 = 1
  · have h' : (k + r + 1) % 2 ≠ 1 := by omega
    simpa only [late, filter_insert, h, h', ite_true, ite_false] using card_insert_of_notMem hnot₀
  · have h' : (k + r + 1) % 2 = 1 := by omega
    simpa only [late, filter_insert, h, h', ite_true, ite_false] using card_insert_of_notMem hnot₁

theorem interval_balanced (k r : ℕ) :
    (early (Ico k (k + r))).card ≤ (late (Ico k (k + r))).card + 1 ∧
    (late (Ico k (k + r))).card ≤ (early (Ico k (k + r))).card + 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · simp [early, late]
    rcases r with _ | r
    · rw [show k + (0 + 1) = k + 1 by omega, Nat.Ico_succ_singleton]
      have hc := parity_card ({k} : Finset ℕ)
      simp only [card_singleton] at hc
      omega
    · have hprev := ih r (by omega)
      rw [show k + (r + 1 + 1) = k + r + 2 by omega,
        early_interval_add_two, late_interval_add_two]
      omega

lemma suffix_balanced {n k : ℕ} (hk : k ≤ n) :
    (early (Ico k n)).card ≤ (late (Ico k n)).card + 1 ∧
    (late (Ico k n)).card ≤ (early (Ico k n)).card + 1 := by
  have h := interval_balanced k (n - k)
  have heq : k + (n - k) = n := by omega
  simpa only [heq] using h

theorem suffix_minimum {n k : ℕ} (hk : k + 10 ≤ n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = singletonColumn k := by
  have hbal := suffix_balanced (show k ≤ n by omega)
  have hcard := parity_card (Ico k n)
  rw [Nat.card_Ico] at hcard
  have hp : 5 ≤ (early (Ico k n)).card := by omega
  have hq : 5 ≤ (late (Ico k n)).card := by omega
  exact minimum_iff_singleton (by omega) (by simp; omega)
    (fun i hi => (mem_Ico.mp hi).1) (fun i hi => (mem_Ico.mp hi).2)
    hp hq hbal.1 hbal.2 c

lemma singleton_after (n k : ℕ) :
    after (suffix n k) (singletonColumn k) = suffix n (k + 1) := by
  have hset : Ico k n \ {k} = Ico (k + 1) n := by
    ext i
    simp only [mem_sdiff, mem_Ico, mem_singleton]
    omega
  simp [after, suffix, singletonColumn, hset]

lemma singleton_gain (n k : ℕ) : gain n (suffix n k) (singletonColumn k) = 0 := by
  simp [gain, gainedMatches, singletonColumn]

theorem controlled_suffix_bound {n : ℕ} {s : State} {q : ℤ}
    (hrun : ControlledRun n s q) :
    ∀ k, k ≤ n → s = suffix n k → q ≤ 72 * (n : ℤ) := by
  induction hrun with
  | done =>
    intro k hk hs
    positivity
  | step s c q hv hm ht ih =>
    intro k hk hs
    subst s
    by_cases hlarge : k + 10 ≤ n
    · have hchoice : c = singletonColumn k :=
        (suffix_minimum hlarge c).mp (hm ⟨k, hlarge, rfl⟩)
      subst c
      have htail := ih (k + 1) (by omega) (singleton_after n k)
      simpa only [singleton_gain, zero_add] using htail
    · apply small_tail_bound (s := suffix n k)
      · simp only [suffix, Nat.card_Ico]
        omega
      · intro i hi
        exact (mem_Ico.mp hi).2
      · exact Run.step _ _ _ hv (controlled_is_run ht)

theorem controlled_bound {n : ℕ} {q : ℤ} (h : ControlledRun n (initial n) q) :
    q ≤ 72 * (n : ℤ) :=
  controlled_suffix_bound h 0 (Nat.zero_le n) rfl

theorem greedy_bound {n : ℕ} {q : ℤ} (h : GreedyRun n (initial n) q) :
    q ≤ 72 * (n : ℤ) := controlled_bound (greedy_is_controlled h)

end GreedyTrace
