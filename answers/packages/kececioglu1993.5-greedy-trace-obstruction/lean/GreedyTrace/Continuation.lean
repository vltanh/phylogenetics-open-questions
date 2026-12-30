module

public import GreedyTrace.ClosedForm

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma controlled_step {n k : ℕ} (hk : k + 10 ≤ n) (q : ℤ) :
    ControlledRun n (suffix n k) q ↔ ControlledRun n (suffix n (k+1)) q := by
  constructor
  · intro h
    generalize hs : suffix n k = s at h
    cases h with
    | done => simp [suffix] at hs
    | step s c u hv hm ht =>
      subst s
      have hc := (suffix_minimum hk c).mp (hm ⟨k,hk,rfl⟩)
      subst c
      rw [singleton_after] at ht
      rwa [singleton_gain, zero_add]
  · intro h
    have hm := (suffix_minimum hk _).mpr rfl
    rw [← singleton_after] at h
    have h' := ControlledRun.step _ _ _ hm.1 (fun _ => hm) h
    rwa [singleton_gain, zero_add] at h'

lemma controlled_nine {n : ℕ} (hn : 9 ≤ n) (q : ℤ) :
    ControlledRun n (initial n) q ↔ ControlledRun n (suffix n (n-9)) q := by
  have h : ∀ k, k ≤ n-9 → (ControlledRun n (suffix n k) q ↔
      ControlledRun n (suffix n (n-9)) q) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact Iff.rfl
    | of_succ k hk ih => exact (controlled_step (by omega) q).trans ih
  exact h 0 (Nat.zero_le _)

lemma nine_best {n : ℕ} (hn : 9 ≤ n) :
    bestJoint n (Ico (n-9) n) = 56 * (n : ℤ) - 20 := by
  rw [best_suffix (by omega), show n - (n-9) = 9 by omega]
  norm_num [bestValue, show Nat.choose 9 2 = 36 by decide]
  ring

lemma finish_small {n : ℕ} {R : Finset ℕ} (hR : R.card ≤ 9) :
    ControlledRun n ⟨R,0⟩ (bestJoint n R) := by
  have h : ¬PrefixState n ⟨R,0⟩ := by
    rintro ⟨k,hk,he⟩
    have hr : R = Ico k n := congrArg State.remaining he
    rw [hr, Nat.card_Ico] at hR
    omega
  unfold bestJoint
  cases le_total (jointValue n false R) (jointValue n true R) with
  | inl hl =>
    rw [max_eq_right hl]
    have ht := finish_columns (n := n) (empty_subset R) (fun hp => False.elim (h hp))
    simpa [jointValue, pairValue, side, early] using ht
  | inr hl =>
    rw [max_eq_left hl]
    have ht := finish_columns (n := n) (Subset.refl R) (fun hp => False.elim (h hp))
    simpa [jointValue, pairValue, side, late] using ht

theorem exact_continuation {n : ℕ} (hn : 9 ≤ n) :
    ControlledRun n (initial n) (56 * (n : ℤ) - 20) ∧
    ∀ q, ControlledRun n (initial n) q → q ≤ 56 * (n : ℤ) - 20 := by
  have hc : (Ico (n-9) n).card = 9 := by rw [Nat.card_Ico]; omega
  rw [← nine_best hn]
  constructor
  · exact (controlled_nine hn _).mpr (finish_small hc.le)
  · intro q hq
    have h := controlled_is_run ((controlled_nine hn q).mp hq)
    exact run_optimum_bound (fun _ hi => (mem_Ico.mp hi).2) (by omega) h

end

end GreedyTrace
