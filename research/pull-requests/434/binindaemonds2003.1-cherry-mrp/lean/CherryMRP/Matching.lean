import CherryMRP.Parsimony

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

@[simp] theorem matching_empty : Matching (∅ : Family α) := by simp [Matching]

@[simp] theorem weight_empty (w : Finset α → ℚ) : weight w ∅ = 0 := by simp [weight]

@[simp] theorem mem_matchingFamily {E M : Family α} :
    M ∈ matchingFamily E ↔ M ⊆ E ∧ Matching M := by
  classical
  simp [matchingFamily]

theorem matching_mono {M N : Family α} (hM : Matching M) (hNM : N ⊆ M) :
    Matching N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun e he f hf hne => hM.2 e (hNM he) f (hNM hf) hne⟩

theorem weight_le_number {E M : Family α} (w : Finset α → ℚ)
    (hME : M ⊆ E) (hM : Matching M) : weight w M ≤ matchingNumber E w := by
  classical
  unfold matchingNumber
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (mem_matchingFamily.mpr ⟨hME, hM⟩))

theorem number_le {E : Family α} {w : Finset α → ℚ} {b : ℚ}
    (h : ∀ M, M ⊆ E → Matching M → weight w M ≤ b) :
    matchingNumber E w ≤ b := by
  classical
  unfold matchingNumber
  apply Finset.max'_le
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨M, hM, rfl⟩
  exact h M (mem_matchingFamily.mp hM).1 (mem_matchingFamily.mp hM).2

theorem exists_max_matching (E : Family α) (w : Finset α → ℚ) :
    ∃ M, MaxMatching E w M := by
  classical
  have hne : (matchingFamily E).Nonempty := ⟨∅, by simp⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (matchingFamily E) (weight w) hne
  rcases mem_matchingFamily.mp hM with ⟨hME, hmatch⟩
  refine ⟨M, hME, hmatch, le_antisymm (weight_le_number w hME hmatch) ?_⟩
  exact number_le (fun N hNE hN => hmax N (mem_matchingFamily.mpr ⟨hNE, hN⟩))

theorem number_mono {E F : Family α} (w : Finset α → ℚ) (hEF : E ⊆ F) :
    matchingNumber E w ≤ matchingNumber F w := by
  exact number_le (fun M hME hM => weight_le_number w (hME.trans hEF) hM)

theorem number_nonnegative (E : Family α) (w : Finset α → ℚ) :
    0 ≤ matchingNumber E w := by
  simpa using weight_le_number w (Finset.empty_subset E) matching_empty

theorem weight_mono {M N : Family α} {w : Finset α → ℚ}
    (hMN : M ⊆ N) (hw : ∀ e ∈ N, 0 ≤ w e) : weight w M ≤ weight w N := by
  unfold weight
  exact Finset.sum_le_sum_of_subset_of_nonneg hMN (fun e he _ => hw e he)

theorem matching_union {M N : Family α}
    (hM : Matching M) (hN : Matching N)
    (hc : ∀ e ∈ M, ∀ f ∈ N, Disjoint e f) : Matching (M ∪ N) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hM.1 e he
    · exact hN.1 e he
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he | he <;>
      rcases Finset.mem_union.mp hf with hf | hf
    · exact hM.2 e he f hf hne
    · exact hc e he f hf
    · exact (hc f hf e he).symm
    · exact hN.2 e he f hf hne

theorem cross_disjoint_edges {E F : Family α}
    (hE : ∀ e ∈ E, e.Nonempty)
    (hc : ∀ e ∈ E, ∀ f ∈ F, Disjoint e f) : Disjoint E F := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hd := hc e he e hf
  rcases hE e he with ⟨x, hx⟩
  exact Finset.disjoint_left.mp hd hx hx

/-- Independent vertex blocks factorize weighted matching exactly. -/
theorem matching_number_union {E F : Family α} (w : Finset α → ℚ)
    (hE : ∀ e ∈ E, e.card = 2) (hF : ∀ e ∈ F, e.card = 2)
    (hc : ∀ e ∈ E, ∀ f ∈ F, Disjoint e f) :
    matchingNumber (E ∪ F) w = matchingNumber E w + matchingNumber F w := by
  classical
  have hEF : Disjoint E F := cross_disjoint_edges
    (fun e he => Finset.card_pos.mp (by rw [hE e he]; omega)) hc
  apply le_antisymm
  · apply number_le
    intro M hM hmatch
    let A := M ∩ E
    let B := M ∩ F
    have hA : A ⊆ E := Finset.inter_subset_right
    have hB : B ⊆ F := Finset.inter_subset_right
    have hmA : Matching A := matching_mono hmatch Finset.inter_subset_left
    have hmB : Matching B := matching_mono hmatch Finset.inter_subset_left
    have hAB : Disjoint A B := hEF.mono hA hB
    have hun : A ∪ B = M := by
      ext e
      simp only [A, B, Finset.mem_union, Finset.mem_inter]
      constructor
      · tauto
      · intro he
        have : e ∈ E ∨ e ∈ F := Finset.mem_union.mp (hM he)
        tauto
    have hw : weight w M = weight w A + weight w B := by
      rw [← hun]
      exact Finset.sum_union hAB
    rw [hw]
    exact add_le_add (weight_le_number w hA hmA) (weight_le_number w hB hmB)
  · obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching E w
    obtain ⟨N, hNF, hN, hvN⟩ := exists_max_matching F w
    have hm : Matching (M ∪ N) := matching_union hM hN
      (fun e he f hf => hc e (hME he) f (hNF hf))
    have hsub : M ∪ N ⊆ E ∪ F := Finset.union_subset_union hME hNF
    have hd : Disjoint M N := hEF.mono hME hNF
    have hw : weight w (M ∪ N) = weight w M + weight w N := Finset.sum_union hd
    have hh := weight_le_number w hsub hm
    rw [hw, hvM, hvN] at hh
    exact hh

/-- The two induced taxon graphs in a clade query are independent. -/
theorem split_number (X C : Finset α) (w : Finset α → ℚ) :
    matchingNumber (splitPairs X C) w =
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w := by
  apply matching_number_union w
  · intro e he; exact (mem_pairs.mp he).2
  · intro e he; exact (mem_pairs.mp he).2
  · intro e he f hf
    apply Finset.disjoint_left.mpr
    intro x hx hxf
    have hxC := (mem_pairs.mp he).1 hx
    have hxout := (mem_pairs.mp hf).1 hxf
    exact (Finset.mem_sdiff.mp hxout).2 hxC

end
end CherryMRP
