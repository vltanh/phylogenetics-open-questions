module

public import MulticopyScoring.Search
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

/-- `thm:margin` A maximizer misses at most the number of classes contradicting truth. -/
theorem missed_classes {I T : Type*} [DecidableEq I] (pool : Finset I) (accept : T → Finset I)
    (subset : ∀ t, accept t ⊆ pool) (truth best : T)
    (h : (accept truth).card ≤ (accept best).card) :
    (accept truth \ accept best).card ≤ (pool \ accept truth).card := by
  have hi : accept truth \ accept best ⊆ pool \ accept best :=
    sdiff_subset_sdiff (subset truth) (Subset.refl _)
  apply (card_le_card hi).trans
  rw [card_sdiff_of_subset (subset best), card_sdiff_of_subset (subset truth)]
  omega

/-- `thm:margin` A strict class margin identifies the target in the constrained search. -/
theorem recover {S I : Type*} [DecidableEq S] [DecidableEq I]
    (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) (truth : Decision (Paint S)) (ht : truth ∈ choices P)
    (pool : Finset I) (accept : Decision (Paint S) → Finset I)
    (subset : ∀ t, accept t ⊆ pool)
    (hs : ∀ t ∈ choices P, score (exactWeight forest) t = (accept t).card)
    (correct : Decision (Paint S) → Prop)
    (gap : ∀ t ∈ choices P, ¬ correct t →
      (pool \ accept truth).card < (accept truth \ accept t).card) :
    correct (optimum (twice forest) P) := by
  have opt := (native_optimal forest hf P).1
  have h := opt.2 truth ht
  rw [hs _ ht, hs _ opt.1] at h
  by_contra hn
  exact (not_lt_of_ge (missed_classes pool accept subset _ _ h)) (gap _ opt.1 hn)

/-- `thm:coverage` Product sampling gives the exact miss probability for one witness. -/
theorem independent_miss {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hn : ∑ w, μ w = 1)
    (test : Ω → Bool) (k : ℕ) :
    (∑ x : Fin k → Ω, ∏ j, if test (x j) then 0 else μ (x j)) =
      (1 - ∑ w, if test w then μ w else 0)^k := by
  have h : (∑ w, if test w then 0 else μ w) = 1 - ∑ w, if test w then μ w else 0 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← hn]
    apply sum_congr rfl
    intro w _
    cases h : test w <;> simp
  rw [← Fintype.prod_sum (fun (_ : Fin k) (w : Ω) => if test w then 0 else μ w)]
  simp [h]

/-- `thm:coverage` Observing all required witnesses gives a union bound on recovery. -/
theorem coverage_bound {Ω I : Type*} [Fintype Ω] (μ : Ω → ℝ) (hm : ∀ w, 0 ≤ μ w)
    (hn : ∑ w, μ w = 1) (tests : Finset I) (observe : I → Ω → Bool) (k : ℕ)
    (success : (Fin k → Ω) → Bool)
    (hc : ∀ x, (∀ i ∈ tests, ∃ j, observe i (x j) = true) → success x = true) :
    1 - (∑ i ∈ tests, (1 - ∑ w, if observe i w then μ w else 0)^k) ≤
      ∑ x : Fin k → Ω, if success x then ∏ j, μ (x j) else 0 := by
  have total : (∑ x : Fin k → Ω, ∏ j, μ (x j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (w : Ω) => μ w)]
    simp [hn]
  simp_rw [← independent_miss μ hn _ k]
  rw [sub_le_iff_le_add, sum_comm (s := tests), ← sum_add_distrib, ← total]
  apply sum_le_sum
  intro x _
  have h (i : I) : 0 ≤ ∏ j, if observe i (x j) then 0 else μ (x j) := by
    apply prod_nonneg
    intro j _
    split
    · exact le_rfl
    · exact hm _
  by_cases hs : success x = true
  · simp only [hs, ite_true]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => h i)
  · have bad : ¬ ∀ i ∈ tests, ∃ j, observe i (x j) = true := fun he => hs (hc x he)
    push Not at bad
    obtain ⟨i,hi,hmiss⟩ := bad
    simp [hs]
    have hw := single_le_sum (fun a (_ : a ∈ tests) => h a) hi
    simpa [hmiss] using hw

end MulticopyScoring
