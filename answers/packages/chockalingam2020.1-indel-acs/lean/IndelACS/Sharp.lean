import IndelACS.Sweep

namespace IndelACS

noncomputable section

/-- The witness uses k deletions and one matching column, with all k+1
ways of splitting the deletions around that column. -/
theorem sharp_interval (k i : ℕ) (hi : i ≤ k) :
    AnchoredInterval (sharpAnchor k) k i (i + k + 1) := by
  have hsplit : List.replicate k false =
      List.replicate i false ++ List.replicate (k - i) false := by
    rw [← List.replicate_add]
    congr 1
    omega
  refine ⟨k - i, i, List.replicate (k - i) false, [],
    List.replicate i false, [], by omega,
    ⟨List.replicate i false, hsplit⟩, ⟨[], rfl⟩,
    ⟨List.replicate (k - i) false, hsplit⟩, ⟨[], rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa using delete_all (List.replicate (k - i) false)
  · simpa using delete_all (List.replicate i false)
  · simp [sharpAnchor]; omega
  · simp [sharpAnchor]; omega

theorem sharp_profile (k i : ℕ) (hi : i ≤ k) :
    compressedProfile (sharpAnchor k) k i = k + 1 := by
  classical
  rw [← exactProfile_eq_compressed]
  apply Nat.le_antisymm
  · have h := exactProfile_length_bound (sharpAnchor k) k i
    simpa [Nat.add_comm] using h
  · have hc : Covered (sharpAnchor k) k i (i + (k + 1)) := by
      refine ⟨by omega, i, i + k + 1, sharp_interval k i hi, le_rfl, ?_⟩
      omega
    have hm : k + 1 ∈ (Finset.range ((sharpSource k).length + 1)).filter
        (fun length => Covered (sharpAnchor k) k i (i + length)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hc⟩
      simp only [sharpSource, List.length_append, List.length_replicate, List.length_singleton]
      omega
    exact Finset.le_sup (f := id) hm

/-- Sharpness is against every feasible interval representation, not merely
against deleting one interval from the proposed family. -/
theorem sharp_minimum_interval_count (k : ℕ) (intervals : Finset (ℕ × ℕ))
    (hvalid : ∀ p ∈ intervals, Realizable (sharpSource k) [true] k p.1 p.2)
    (hcover : ∀ i ≤ k, ∃ p ∈ intervals, p.1 ≤ i ∧ i + (k + 1) ≤ p.2) :
    k + 1 ≤ intervals.card := by
  classical
  let required := (Finset.range (k + 1)).image (fun i => (i, i + k + 1))
  have hsub : required ⊆ intervals := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    obtain ⟨q, hq, hleft, hright⟩ := hcover i hik
    have hlen := realizable_length_bound (hvalid q hq)
    simp only [List.length_singleton] at hlen
    have hfirst : q.1 = i := by omega
    have hlast : q.2 = i + k + 1 := by omega
    have heq : q = (i, i + k + 1) := Prod.ext hfirst hlast
    exact heq ▸ hq
  have hcard : required.card = k + 1 := by
    change ((Finset.range (k + 1)).image (fun i => (i, i + k + 1))).card = k + 1
    have hinj : Set.InjOn (fun i : ℕ => (i, i + k + 1)) (Finset.range (k + 1)) := by
      intro i hi j hj heq
      exact congrArg Prod.fst heq
    rw [Finset.card_image_iff.mpr hinj]
    simp
  rw [← hcard]
  exact Finset.card_le_card hsub

end

end IndelACS
