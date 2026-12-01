module

public import DegreeFive.Signatures

@[expose] public section
namespace DegreeFive
variable {α : Type*} [DecidableEq α]

theorem signatures_card (U : Finset α) : (signatures U).card = U.card ^ 4 := by
  simp only [signatures, Finset.card_product]
  ring

theorem residual_subset (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) (E : Finset (Finset α)) : residual U C s E ⊆ U :=
  Finset.sdiff_subset.trans (hull_subset U C _)

theorem candidate_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (r : ℕ) :
    (candidates U C r).card ≤ 2 * U.card ^ 5 * C.card.choose (r - 4) := by
  classical
  have he (s : Signature α) (E : Finset (Finset α)) :
      ((residualEntries C (residual U C s E)).image (assemble U C s E)).card ≤ 2 * U.card := by
    calc
      _ ≤ (residualEntries C (residual U C s E)).card := Finset.card_image_le
      _ ≤ 2 * (residual U C s E).card := residual_entries_count hW _
      _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (residual_subset U C s E))
  have hs (s : Signature α) :
      ((C.powersetCard (r - 4)).biUnion (fun E =>
        (residualEntries C (residual U C s E)).image (assemble U C s E))).card ≤
        C.card.choose (r - 4) * (2 * U.card) := by
    calc
      _ ≤ ∑ E ∈ C.powersetCard (r - 4),
          ((residualEntries C (residual U C s E)).image (assemble U C s E)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ C.powersetCard (r - 4), 2 * U.card := Finset.sum_le_sum (fun E _ => he s E)
      _ = C.card.choose (r - 4) * (2 * U.card) := by simp
  calc
    (candidates U C r).card ≤ ∑ s ∈ signatures U,
        ((C.powersetCard (r - 4)).biUnion (fun E =>
          (residualEntries C (residual U C s E)).image (assemble U C s E))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ signatures U, C.card.choose (r - 4) * (2 * U.card) :=
      Finset.sum_le_sum (fun s _ => hs s)
    _ = 2 * U.card ^ 5 * C.card.choose (r - 4) := by simp [signatures_card]; ring

theorem decomposition_complete {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) : decompositions C r ⊆ candidates U C r := by
  classical
  intro P hP
  obtain ⟨hPc, hpart, hPC⟩ := Finset.mem_filter.mp hP
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hPc
  obtain ⟨s, hs, E, hE, A, hA, _, heq⟩ :=
    decomposition_signature hW hC hPC hpart (by omega)
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, Finset.mem_biUnion.mpr ⟨E, ?_, ?_⟩⟩
  · simpa [hcard] using hE
  · exact Finset.mem_image.mpr ⟨A, hA, heq⟩

theorem enumeration_exact {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) : enumerated U C r = decompositions C r := by
  classical
  ext P
  constructor
  · intro hP
    obtain ⟨_, hcard, hpart, hPC⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hpart.1, hcard⟩, hpart, hPC⟩
  · intro hP
    have hc := decomposition_complete hW hC r hr hP
    obtain ⟨hPc, hpart, hPC⟩ := Finset.mem_filter.mp hP
    have hcard := (Finset.mem_powersetCard.mp hPc).2
    exact Finset.mem_filter.mpr ⟨hc, hcard, hpart, hPC⟩

theorem decomposition_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) :
    (decompositions C r).card ≤ 2 * U.card ^ 5 * C.card.choose (r - 4) :=
  (Finset.card_le_card (decomposition_complete hW hC r hr)).trans (candidate_count hW r)

theorem degree_five_decompositions {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    (decompositions C 4).card ≤ 2 * U.card ^ 5 := by
  simpa using decomposition_count hW hC 4 (by omega)

/-- Arithmetic envelope for the two preprocessing tables and the published DP.
It is not a claim that Lean has extracted or timed a RAM implementation. -/
theorem degree_five_budget {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n ^ 2) :
    degreeFiveBudget n k ≤ 6 * n ^ 7 := by
  have h1 : n ^ 4 * k ≤ n ^ 6 := by
    calc
      n ^ 4 * k ≤ n ^ 4 * n ^ 2 := Nat.mul_le_mul_left _ hk
      _ = n ^ 6 := by ring
  have h2 : n * k ^ 2 ≤ n ^ 5 := by
    calc
      n * k ^ 2 ≤ n * (n ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
      _ = n ^ 5 := by ring
  have h5 : n ^ 5 ≤ n ^ 7 := by
    calc
      n ^ 5 = n ^ 5 * 1 := by simp
      _ ≤ n ^ 5 * n ^ 2 := Nat.mul_le_mul_left _ (one_le_pow₀ hn)
      _ = n ^ 7 := by ring
  have h6 : n ^ 6 ≤ n ^ 7 := by
    calc
      n ^ 6 = n ^ 6 * 1 := by simp
      _ ≤ n ^ 6 * n := Nat.mul_le_mul_left _ hn
      _ = n ^ 7 := by ring
  unfold degreeFiveBudget
  nlinarith

theorem degree_exponent {n k d : ℕ} (hk : k ≤ n ^ 2) (hd : 5 ≤ d) :
    n ^ 7 * k ^ (d - 5) ≤ n ^ (2 * d - 3) := by
  calc
    n ^ 7 * k ^ (d - 5) ≤ n ^ 7 * (n ^ 2) ^ (d - 5) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = n ^ (7 + 2 * (d - 5)) := by rw [← pow_mul, ← pow_add]
    _ = n ^ (2 * d - 3) := by congr 1; omega

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
/-- An actual rooted weak hierarchy whose associated split system displays
all three quartets on four non-root taxa. -/
theorem strict_scope_example : WeakHierarchy nonCircularExample ∧
    ¬ WeaklyCompatible nonCircularExample := by
  constructor
  · unfold WeakHierarchy
    decide
  · intro h
    have hq : AllThreeQuartets nonCircularExample 1 2 3 4 :=
      ⟨⟨{1,2}, by decide, by unfold SplitDisplays; decide⟩,
       ⟨{1,3}, by decide, by unfold SplitDisplays; decide⟩,
       ⟨{1,4}, by decide, by unfold SplitDisplays; decide⟩⟩
    exact h 1 2 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq

end DegreeFive
