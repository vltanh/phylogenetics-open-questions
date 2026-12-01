import SharedClusters.Atoms

namespace SharedClusters

open Finset
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

theorem mem_localCandidates (S : Finset X) :
    S ∈ localCandidates P Q ↔ Candidate P Q S := by
  classical
  simp only [localCandidates, mem_union, mem_image, mem_filter, mem_univ,
    true_and, and_self]
  constructor
  · rintro (⟨x, ⟨hx, hc⟩, heq⟩ | ⟨⟨x, y⟩, ⟨_, hxy⟩, heq⟩)
    · exact Or.inl ⟨x, hx, hc, heq.symm⟩
    · exact Or.inr ⟨x, y, hxy.1, hxy.2.1, hxy.2.2.1,
        hxy.2.2.2.1, hxy.2.2.2.2, heq.symm⟩
  · rintro (⟨x, hx, hc, rfl⟩ | ⟨x, y, hxy, hx, hy, hax, hay, rfl⟩)
    · exact Or.inl ⟨x, ⟨hx, hc⟩, rfl⟩
    · exact Or.inr ⟨(x, y), ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hxy, hx, hy, hax, hay⟩, rfl⟩

theorem candidate_properties {S : Finset X} (hS : Candidate P Q S) :
    Common P Q S ∧ 2 ≤ S.card := by
  classical
  rcases hS with ⟨x, hx, hc, rfl⟩ | ⟨x, y, hxy, hx, hy, hax, hay, rfl⟩
  · exact ⟨atom_common hx, hc⟩
  · have h := common_union (atom_common hx) (atom_common hy)
    rw [hax, hay] at h
    refine ⟨by simpa using h, ?_⟩
    simp [hxy]

theorem atom_singleton_of_small {x : X} (hx : (atom P Q x).card < 2) :
    atom P Q x = {x} := by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (self_mem_atom x)
  · simpa using (show (atom P Q x).card ≤ 1 by omega)

/-- Every nontrivial shared union contains one of the explicit local candidates.
This is the step that removes exponential subset enumeration. -/
theorem candidate_subset {S : Finset X} (hS : Common P Q S) (hcard : 2 ≤ S.card) :
    ∃ C : Finset X, Candidate P Q C ∧ C ⊆ S := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hsx := common_safe hS hx
  have hsy := common_safe hS hy
  by_cases hcx : 2 ≤ (atom P Q x).card
  · exact ⟨atom P Q x, Or.inl ⟨x, hsx, hcx, rfl⟩, atom_subset_common hS hx⟩
  by_cases hcy : 2 ≤ (atom P Q y).card
  · exact ⟨atom P Q y, Or.inl ⟨y, hsy, hcy, rfl⟩, atom_subset_common hS hy⟩
  refine ⟨{x, y}, Or.inr ⟨x, y, hxy, hsx, hsy,
    atom_singleton_of_small (by omega), atom_singleton_of_small (by omega), rfl⟩, ?_⟩
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

/-- Exact characterization of the inclusion-minimal nontrivial local unions. -/
theorem candidate_iff_inclusion_minimal (S : Finset X) :
    Candidate P Q S ↔ Common P Q S ∧ 2 ≤ S.card ∧
      ∀ R : Finset X, Common P Q R → 2 ≤ R.card → R ⊆ S → R = S := by
  classical
  constructor
  · intro hS
    refine ⟨(candidate_properties hS).1, (candidate_properties hS).2, ?_⟩
    intro R hR hRc hRS
    rcases hS with ⟨x, hx, hc, rfl⟩ | ⟨x, y, hxy, hx, hy, hax, hay, rfl⟩
    · have hRn : R.Nonempty := card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hRn
      have hxz := (mem_atom x z).mp (hRS hz)
      apply subset_antisymm hRS
      rw [atom_eq_of_reach hxz]
      exact atom_subset_common hR hz
    · have hSc : ({x, y} : Finset X).card = 2 := by simp [hxy]
      exact eq_of_subset_of_card_le hRS (by omega)
  · rintro ⟨hS, hc, hmin⟩
    obtain ⟨C, hC, hCS⟩ := candidate_subset hS hc
    have heq := hmin C (candidate_properties hC).1 (candidate_properties hC).2 hCS
    simpa [heq] using hC

theorem weight_mono (w : X → ℕ) {S T : Finset X} (hST : S ⊆ T) :
    weight w S ≤ weight w T := by
  exact Finset.sum_le_sum_of_subset hST

@[simp] theorem unit_weight (S : Finset X) : weight (fun _ : X => 1) S = S.card := by
  simp [weight]

/-- Only the two cheapest eligible singleton atoms need be compared. -/
theorem two_minima_pair_weight (w : X → ℕ) (K : Finset X) {x y a b : X}
    (hxy : x ≠ y) (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K)
    (hfirst : ∀ z ∈ K, w x ≤ w z)
    (hsecond : ∀ z ∈ K, z ≠ x → w y ≤ w z) :
    weight w {x, y} ≤ weight w {a, b} := by
  simp only [weight, sum_insert, mem_singleton, hxy, hab, not_false_eq_true,
    sum_singleton]
  by_cases hax : a = x
  · subst a
    have hbx : b ≠ x := Ne.symm hab
    have hh := hsecond b hb hbx
    omega
  · by_cases hbx : b = x
    · subst b
      have hh := hsecond a ha hax
      omega
    · have h1 := hfirst a ha
      have h2 := hsecond b hb hbx
      omega

theorem local_budget_iff (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Common P Q S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ localCandidates P Q, weight w C ≤ k := by
  constructor
  · rintro ⟨S, hS, hc, hk⟩
    obtain ⟨C, hC, hCS⟩ := candidate_subset hS hc
    exact ⟨C, (mem_localCandidates C).mpr hC, (weight_mono w hCS).trans hk⟩
  · rintro ⟨C, hC, hk⟩
    have hp := candidate_properties ((mem_localCandidates C).mp hC)
    exact ⟨C, hp.1, hp.2, hk⟩

end SharedClusters
