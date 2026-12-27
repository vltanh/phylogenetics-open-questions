module

public import TemporalAugmentation.Extraction
public import TemporalAugmentation.Construction

@[expose] public section

namespace TemporalAugmentation

open Finset

private theorem graph_size_bound {n : ℕ} (E : GraphEdges n) : E.card ≤ n * n := by
  simpa using card_le_card (subset_univ E)

private theorem cover_size_bound {n : ℕ} (C : Finset (Fin n)) : C.card ≤ n := by
  simpa using card_le_card (subset_univ C)

theorem decision_reduction {n : ℕ} (E : GraphEdges n) (k : ℕ)
    (hE : simpleGraph E) (hk : k ≤ n) :
    (∃ C, cover E C ∧ C.card ≤ k) ↔
    ∃ H, feasible H ∧ explainsAlignment E H (2 * E.card) ∧ H.card ≤ E.card + k := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    obtain ⟨H, hf, _, hscore, hc⟩ := augmentation_from_cover E C hE hC
    exact ⟨H, hf, hscore, by omega⟩
  · rintro ⟨H, hH, hscore, hcard⟩
    have hl : H.card ≤ transferLimit n := by
      have hh := graph_size_bound E
      unfold transferLimit
      omega
    obtain ⟨hC, hc⟩ := cover_from_augmentation E H hE hH hl hscore
    exact ⟨projectedCover H, hC, by omega⟩

theorem transfer_optimum {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hmin : minimumCoverSize E τ) :
    minimumTransfers E (E.card + τ) := by
  obtain ⟨⟨C, hC, hτ⟩, hmin⟩ := hmin
  obtain ⟨H, hH, _, hscore, hsize⟩ := augmentation_from_cover E C hE hC
  refine ⟨⟨H, hH, hscore, hsize.trans (congrArg (E.card + ·) hτ)⟩, ?_⟩
  intro A hA hs
  by_cases hl : A.card ≤ transferLimit n
  · obtain ⟨hc, hh⟩ := cover_from_augmentation E A hE hA hl hs
    exact (Nat.add_le_add_left (hmin _ hc) E.card).trans hh
  · have h₁ := cover_size_bound C
    have h₂ := graph_size_bound E
    unfold transferLimit at hl
    omega

theorem transfer_approximation_bounds {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hdeg : allDegreesAtMost E 3)
    (hmin : minimumCoverSize E τ) :
    E.card + τ ≤ 4 * τ ∧
    ∀ H, feasible H → explainsAlignment E H (2 * E.card) →
      ∃ C, cover E C ∧ C.card - τ ≤ H.card - (E.card + τ) := by
  classical
  obtain ⟨⟨C, hC, hτ⟩, _⟩ := hmin
  constructor
  · let incident (u : Fin n) := E.filter (fun e => e.1 = u ∨ e.2 = u)
    have hh : E ⊆ C.biUnion incident := by
      intro e he
      rcases hC e he with h | h
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨he, Or.inr rfl⟩⟩
    have hcard : E.card ≤ 3 * C.card := calc
      E.card ≤ (C.biUnion incident).card := card_le_card hh
      _ ≤ ∑ u ∈ C, (incident u).card := card_biUnion_le
      _ ≤ ∑ _ ∈ C, (3 : ℕ) := sum_le_sum (fun u _ => hdeg u)
      _ = 3 * C.card := by simp [Nat.mul_comm]
    omega
  · intro H hH hscore
    by_cases hl : H.card ≤ transferLimit n
    · obtain ⟨hc, hh⟩ := cover_from_augmentation E H hE hH hl hscore
      exact ⟨projectedCover H, hc, by omega⟩
    · refine ⟨univ, (fun _ _ => Or.inl (mem_univ _)), ?_⟩
      have hh := graph_size_bound E
      simp
      unfold transferLimit at hl
      omega

end TemporalAugmentation
