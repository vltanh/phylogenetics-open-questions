module

public import GreedyTrace.Defs

@[expose] public section
namespace GreedyTrace

open Finset
open scoped BigOperators

lemma weight_pos (n i : ℕ) : 0 < matchWeight n i := by
  unfold matchWeight
  positivity

lemma weight_lower (n i : ℕ) : 3 * (n : ℤ) ≤ matchWeight n i := by
  unfold matchWeight
  omega

lemma weight_upper {n i : ℕ} (hi : i < n) : matchWeight n i ≤ 4 * (n : ℤ) := by
  unfold matchWeight
  omega

lemma weight_strict {n i j : ℕ} (h : i < j) : matchWeight n i < matchWeight n j := by
  unfold matchWeight
  omega

lemma early_subset (R : Finset ℕ) : early R ⊆ R := filter_subset _ _
lemma late_subset (R : Finset ℕ) : late R ⊆ R := filter_subset _ _

lemma early_late_disjoint (R S : Finset ℕ) : Disjoint (early R) (late S) := by
  apply disjoint_left.mpr
  intro i hi hj
  simp only [early, late, mem_filter] at hi hj
  omega

lemma early_union_late (R : Finset ℕ) : early R ∪ late R = R := by
  ext i
  have hp : i % 2 = 0 ∨ i % 2 = 1 := by
    have h := Nat.mod_lt i (by decide : 0 < 2)
    omega
  rcases hp with hp | hp <;> simp [early, late, hp]

lemma parity_card (R : Finset ℕ) : (early R).card + (late R).card = R.card := by
  rw [← card_union_of_disjoint (early_late_disjoint R R), early_union_late]

lemma early_mono {C R : Finset ℕ} (h : C ⊆ R) : early C ⊆ early R := by
  intro i hi
  simpa only [early, mem_filter] using And.intro (h (mem_filter.mp hi).1) (mem_filter.mp hi).2

lemma late_mono {C R : Finset ℕ} (h : C ⊆ R) : late C ⊆ late R := by
  intro i hi
  simpa only [late, mem_filter] using And.intro (h (mem_filter.mp hi).1) (mem_filter.mp hi).2

lemma early_inter {C R : Finset ℕ} (h : C ⊆ R) : early R ∩ C = early C := by
  ext i
  simp only [early, mem_inter, mem_filter]
  constructor
  · rintro ⟨⟨_, he⟩, hi⟩
    exact ⟨hi, he⟩
  · rintro ⟨hi, he⟩
    exact ⟨⟨h hi, he⟩, hi⟩

lemma early_difference_card {C R : Finset ℕ} (h : C ⊆ R) :
    (early R \ C).card + (early C).card = (early R).card := by
  have heq : early R \ C = early R \ early C := by
    ext i
    simp only [early, mem_sdiff, mem_filter]
    tauto
  rw [heq]
  exact card_sdiff_add_card_eq_card (early_mono h)

lemma lost_count {C R : Finset ℕ} (h : C ⊆ R) :
    ((early R \ C) ∪ late C).card + (early C).card =
      (early R).card + (late C).card := by
  have hd : Disjoint (early R \ C) (late C) :=
    (early_late_disjoint R C).mono_left sdiff_subset
  rw [card_union_of_disjoint hd]
  have hc := early_difference_card h
  omega

lemma sum_weight_lower (n : ℕ) (R : Finset ℕ) :
    3 * (n : ℤ) * (R.card : ℤ) ≤ ∑ i ∈ R, matchWeight n i := by
  calc
    3 * (n : ℤ) * (R.card : ℤ) = ∑ _i ∈ R, 3 * (n : ℤ) := by simp; ring
    _ ≤ ∑ i ∈ R, matchWeight n i := sum_le_sum (fun i _ => weight_lower n i)

lemma sum_weight_nonneg (n : ℕ) (R : Finset ℕ) :
    0 ≤ ∑ i ∈ R, matchWeight n i := by
  exact sum_nonneg (fun i _ => (weight_pos n i).le)

lemma sum_weight_upper {n : ℕ} {R : Finset ℕ} (hR : ∀ i ∈ R, i < n) :
    (∑ i ∈ R, matchWeight n i) ≤ (R.card : ℤ) * (4 * (n : ℤ)) := by
  calc
    (∑ i ∈ R, matchWeight n i) ≤ ∑ _i ∈ R, 4 * (n : ℤ) :=
      sum_le_sum (fun i hi => weight_upper (hR i hi))
    _ = _ := by simp

lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a.succ + b = (a + b) + 1 by omega,
      Nat.choose_succ_succ' (a + b) 1, Nat.choose_one_right, ih,
      Nat.choose_succ_succ a 1, Nat.choose_one_right]
    ring

lemma choose_partition {C R : Finset ℕ} (h : C ⊆ R) :
    C.card.choose 2 + (R \ C).card.choose 2 ≤ R.card.choose 2 := by
  have hc := card_sdiff_add_card_eq_card h
  have he : R.card = C.card + (R \ C).card := by omega
  rw [he, choose_two_add]
  omega

lemma gained_subset (s : State) (c : Column) : gainedMatches s c ⊆ c.nodes := by
  unfold gainedMatches
  split
  · split
    · exact early_subset _
    · split
      · exact late_subset _
      · exact empty_subset _
  · exact empty_subset _

lemma gain_le_budget (n : ℕ) (s : State) (c : Column) : gain n s c ≤ budget n c.nodes := by
  unfold gain budget
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (gained_subset s c)
    (fun i _ _ => (weight_pos n i).le))

lemma budget_split {n : ℕ} {R C : Finset ℕ} (h : C ⊆ R) :
    budget n C + budget n (R \ C) ≤ budget n R := by
  have hc : (C.card.choose 2 : ℤ) + ((R \ C).card.choose 2 : ℤ) ≤
      (R.card.choose 2 : ℤ) := by exact_mod_cast choose_partition h
  have hs := sum_sdiff h (f := fun i => matchWeight n i)
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (n : ℤ) by positivity)
  unfold budget
  nlinarith

theorem run_le_budget {n : ℕ} {s : State} {q : ℤ} (hr : Run n s q) :
    q ≤ budget n s.remaining := by
  induction hr with
  | done => simp [budget]
  | step s c q hv ht ih =>
    have hg := gain_le_budget n s c
    have hb := budget_split (n := n) hv.1
    change q ≤ budget n (s.remaining \ c.nodes) at ih
    linarith

theorem controlled_is_run {n : ℕ} {s : State} {q : ℤ}
    (h : ControlledRun n s q) : Run n s q := by
  induction h with
  | done => exact Run.done
  | step s c q hv hm ht ih => exact Run.step s c q hv ih

theorem greedy_is_controlled {n : ℕ} {s : State} {q : ℤ}
    (h : GreedyRun n s q) : ControlledRun n s q := by
  induction h with
  | done => exact ControlledRun.done
  | step s c q hm ht ih =>
    exact ControlledRun.step s c q hm.1 (fun _ => hm) ih

theorem small_tail_bound {n : ℕ} {s : State} {q : ℤ}
    (hcard : s.remaining.card ≤ 9) (hindices : ∀ i ∈ s.remaining, i < n)
    (hrun : Run n s q) : q ≤ 72 * (n : ℤ) := by
  have hc : (s.remaining.card.choose 2 : ℤ) ≤ 36 := by
    have h := Nat.choose_le_choose 2 hcard
    exact_mod_cast h
  have hr : (s.remaining.card : ℤ) ≤ 9 := by exact_mod_cast hcard
  have hs := sum_weight_upper hindices
  have hb := run_le_budget hrun
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hc hn
  have hmul' := mul_le_mul_of_nonneg_right hr (show 0 ≤ 4 * (n : ℤ) by positivity)
  unfold budget at hb
  nlinarith

theorem clique_alignment_lower (n : ℕ) :
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  have h : 0 ≤ ∑ i : Fin n,
      if (0 : ℕ) = i.val % 2 then matchWeight n i.val else 0 := by
    apply sum_nonneg
    intro i _
    split
    · exact (weight_pos n i.val).le
    · exact le_rfl
  have heq : alignmentScore (cliqueAlignment n) =
      (n.choose 2 : ℤ) * (n : ℤ) +
        ∑ i : Fin n, if (0 : ℕ) = i.val % 2 then matchWeight n i.val else 0 := by
    simp [alignmentScore, cliqueAlignment, card_powersetCard]
    apply sum_congr rfl
    intro i _
    by_cases hi : (0 : ℕ) = i.val % 2 <;> simp [hi]
  rw [heq]
  unfold cliqueLowerBound
  nlinarith

end GreedyTrace
