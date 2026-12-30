module

public import FrequencyUniqueness.Matching

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

open Finset

theorem compatible_permuted {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (σ : Equiv.Perm (Copy n)) : Compatible (permuted H σ) := by
  intro c d
  obtain ⟨a, b, hab⟩ := hH c d
  exact ⟨a, b, fun x => hab (σ.symm x)⟩

theorem hitting_moved_witnesses_unique {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) (σ : Equiv.Perm (Copy n))
    (hhit : ∀ A ∈ minimalShoreFamily (shores H), Hit (moved A σ)) :
    UniquePhase (permuted H σ) := by
  classical
  apply both_homozygotes_unique _ (compatible_permuted H hH σ)
  intro c b
  have hmem : shore H c b ∈ shores H :=
    Finset.mem_image.mpr ⟨(c, b), Finset.mem_univ _, rfl⟩
  obtain ⟨A, hA, hsub⟩ := contains_minimal (shores H) hmem
  obtain ⟨i, hi0, hi1⟩ := hhit A (Finset.mem_filter.mpr ⟨hA.1, hA⟩)
  exact ⟨i, (mem_shore H c b _).mp (hsub ((mem_moved _ _ _).mp hi0)),
    (mem_shore H c b _).mp (hsub ((mem_moved _ _ _).mp hi1))⟩

theorem probability_union_bound {X I : Type*} [Fintype X] [DecidableEq X]
    (F : Finset I) (E : I → Finset X) :
    probability (F.biUnion E) ≤ ∑ i ∈ F, probability (E i) := by
  classical
  unfold probability
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_biUnion_le (s := F) (t := E))

/-- Exact data-dependent bound, with one term per disjoint minimal state shore. -/
theorem filtered_uniqueness_exact_bound {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) :
    probability (badPhase H) ≤
      ∑ A ∈ minimalShoreFamily (shores H), noHitProbability n A.card := by
  classical
  let W := minimalShoreFamily (shores H)
  have hsub : badPhase H ⊆ W.biUnion badShore := by
    intro σ hσ
    simp only [badPhase, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hnot : ¬∀ A ∈ W, Hit (moved A σ) := by
      intro hall
      exact hσ (hitting_moved_witnesses_unique H hH σ hall)
    push Not at hnot
    obtain ⟨A, hA, hmiss⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩⟩
  calc
    probability (badPhase H) ≤ probability (W.biUnion badShore) := probability_mono hsub
    _ ≤ ∑ A ∈ W, probability (badShore A) := probability_union_bound W badShore
    _ = ∑ A ∈ W, noHitProbability n A.card := by simp_rw [matching_no_hit_exact]

/-- Uniform finite-sample bound. There is no factor depending on the number of sites. -/
theorem filtered_uniqueness_bound {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    probability (badPhase H) ≤ ((2 * n / s : ℕ) : ℚ) * noHitProbability n s := by
  classical
  let W := minimalShoreFamily (shores H)
  have hcount : W.card ≤ 2 * n / s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    have hp := matrix_witness_packing H hH s hbal
    simpa [W, Fintype.card_prod, Nat.mul_comm] using hp
  have hsize : ∀ A ∈ W, s ≤ A.card := by
    intro A hA
    have hAF := (Finset.mem_filter.mp hA).1
    obtain ⟨⟨c, b⟩, _, rfl⟩ := Finset.mem_image.mp hAF
    exact hbal c b
  have hq : 0 ≤ noHitProbability n s := by unfold noHitProbability; positivity
  calc
    probability (badPhase H) ≤ ∑ A ∈ W, noHitProbability n A.card :=
      filtered_uniqueness_exact_bound H hH
    _ ≤ ∑ _A ∈ W, noHitProbability n s := by
      apply Finset.sum_le_sum
      intro A hA
      rw [← matching_no_hit_exact]
      exact no_hit_probability_le A s (hsize A hA)
    _ = (W.card : ℚ) * noHitProbability n s := by simp
    _ ≤ ((2 * n / s : ℕ) : ℚ) * noHitProbability n s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hq

end FrequencyUniqueness
