module

public import DistinctRows.Defs
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DistinctRows

/-- Each distinct nonzero row has its own minimal supporting column. -/
theorem rooted_dimension_bound {n m : ℕ} (M : Matrix n m)
    (hD : Distinct M) (hP : RootedCompatible M) : n ≤ m + 1 := by
  classical
  let O (j : Fin m) : Finset (Fin n) := Finset.univ.filter fun i => M i j = true
  have memO : ∀ i j, i ∈ O j ↔ M i j = true := by simp [O]
  have hsig : ∀ i : Fin n, ∃ o : Option (Fin m),
      match o with
      | none => ∀ k, M i k = false
      | some j => M i j = true ∧ ∀ k, M i k = true → (O j).card ≤ (O k).card := by
    intro i
    by_cases h : ∃ j, M i j = true
    · have hex : ∃ d : ℕ, ∃ j, M i j = true ∧ (O j).card = d := by
        obtain ⟨j,hj⟩ := h
        exact ⟨(O j).card, j, hj, rfl⟩
      obtain ⟨j,hj,hcard⟩ := Nat.find_spec hex
      refine ⟨some j, hj, ?_⟩
      intro k hk
      rw [hcard]
      exact Nat.find_min' hex ⟨k,hk,rfl⟩
    · refine ⟨none, ?_⟩
      intro k
      cases hh : M i k <;> simp_all
  let f : Fin n → Option (Fin m) := fun i => Classical.choose (hsig i)
  have hf (i : Fin n) :
      match f i with
      | none => ∀ k, M i k = false
      | some j => M i j = true ∧ ∀ k, M i k = true → (O j).card ≤ (O k).card :=
    Classical.choose_spec (hsig i)
  have hprop : ∀ i r : Fin n, ∀ j : Fin m, M i j = true → M r j = true →
      (∀ k, M i k = true → (O j).card ≤ (O k).card) →
      ∀ k, M i k = true → M r k = true := by
    intro i r j hij hrj hmin k hik
    rcases hP j k with h | h | h
    · exact h r hrj
    · have hsub : O k ⊆ O j := by
        intro a ha
        exact (memO a j).mpr (h a ((memO a k).mp ha))
      have he : O k = O j := Finset.eq_of_subset_of_card_le hsub (hmin k hik)
      apply (memO r k).mp
      rw [he]
      exact (memO r j).mpr hrj
    · exact False.elim (h i ⟨hij,hik⟩)
  have hinj : Function.Injective f := by
    intro i r he
    apply hD
    cases hfi : f i with
    | none =>
      have hi : ∀ k, M i k = false := by simpa [hfi] using hf i
      have hr : ∀ k, M r k = false := by simpa [← he, hfi] using hf r
      funext k
      rw [hi k, hr k]
    | some j =>
      have hi : M i j = true ∧ ∀ k, M i k = true → (O j).card ≤ (O k).card := by
        simpa [hfi] using hf i
      have hr : M r j = true ∧ ∀ k, M r k = true → (O j).card ≤ (O k).card := by
        simpa [← he, hfi] using hf r
      have hir := hprop i r j hi.1 hr.1 hi.2
      have hri := hprop r i j hr.1 hi.1 hr.2
      funext k
      have hik' := hir k
      have hrk' := hri k
      cases hik : M i k <;> cases hrk : M r k <;> simp_all
  simpa using Fintype.card_le_of_injective f hinj

theorem no_rooted_above_dimension {n m : ℕ} (M : Matrix n m)
    (hD : Distinct M) (hlarge : m + 1 < n) : ¬RootedCompatible M := by
  intro hP
  have := rooted_dimension_bound M hD hP
  omega

end DistinctRows
