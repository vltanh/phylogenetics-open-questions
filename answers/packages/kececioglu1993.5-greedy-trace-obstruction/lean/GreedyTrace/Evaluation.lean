module

public import GreedyTrace.Ends

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma interval_total (n k r : ℕ) :
    ∑ i ∈ Ico k (k + r), matchWeight n i =
      (r : ℤ) * matchWeight n k + r.choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, Nat.Ico_succ_right_eq_insert_Ico (by omega),
      sum_insert (by simp), ih, Nat.choose_succ_succ r 1, Nat.choose_one_right]
    unfold matchWeight
    push_cast
    ring

lemma split_value {n k : ℕ} (hk : k + 5 = n) (right : Bool) :
    jointValue n right (side right (Ico k n)) +
      jointValue n (!right) (side (!right) (Ico k n)) = 24 * (n : ℤ) - 10 := by
  let R := Ico k n
  have hs : ∑ i ∈ R, matchWeight n i = 20 * (n : ℤ) - 10 := by
    have h := interval_total n k 5
    rw [hk, show Nat.choose 5 2 = 10 by decide] at h
    change (∑ i ∈ R, matchWeight n i) = _ at h
    rw [h]
    unfold matchWeight
    push_cast
    omega
  have he : (∑ i ∈ early R, matchWeight n i) + (∑ i ∈ late R, matchWeight n i) =
      20 * (n : ℤ) - 10 := by
    rw [← sum_union (early_late_disjoint R R), early_union_late, hs]
  have hp : pairValue n (early R) + pairValue n (late R) = 4 * (n : ℤ) := by
    unfold pairValue R
    rcases five_sizes hk with h|h <;> rw [h.1, h.2] <;>
      norm_num [show Nat.choose 3 2 = 3 by decide] <;> ring
  change jointValue n right (side right R) + jointValue n (!right) (side (!right) R) = _
  unfold jointValue
  rw [side_full (Subset.refl (side right R)), side_full (Subset.refl (side (!right) R))]
  cases right <;> simp only [side, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    linarith

theorem endpoints_score {n : ℕ} {R : Finset ℕ} {q : ℤ} (h : EndRun n R q) :
    ∀ k, k + 5 ≤ n → R = Ico k n → q = 24 * (n : ℤ) - 10 := by
  induction h with
  | «omit» R C right q hm ht ih =>
    intro k hk hr
    subst R
    by_cases he : k + 5 = n
    · cases (end_split he right _).mp hm
    · have hs := (end_threshold (show k + 6 ≤ n by omega) right _).mp hm
      have hc : C = {k} := congrArg Column.nodes hs
      subst C
      have ha := congrArg State.remaining (singleton_after n k)
      have ht' := ih (k + 1) (by omega) ha
      simp [pairValue, ht']
  | take R C right q hm ht =>
    intro k hk hr
    subst R
    by_cases he : k + 5 = n
    · have hs := (end_split he right _).mp hm
      have hc : C = side right (Ico k n) := congrArg Column.nodes hs
      subst C
      rw [side_complement] at ht
      rw [last_score (side_full (Subset.refl _)) ht]
      exact split_value he right
    · cases (end_threshold (show k + 6 ≤ n by omega) right _).mp hm

theorem exact_greedy {n : ℕ} (hn : 5 ≤ n) (q : ℤ) :
    GreedyRun n (initial n) q ↔ q = 24 * (n : ℤ) - 10 := by
  have hs : ∀ r, GreedyRun n (initial n) r → r = 24 * (n : ℤ) - 10 :=
    fun _ h => endpoints_score ((greedy_to_ends h).1 rfl) 0 (by omega) rfl
  refine ⟨hs q, ?_⟩
  intro h
  obtain ⟨r, hr⟩ := initial_greedy_exists n
  rwa [h, ← hs r hr]

end

end GreedyTrace
