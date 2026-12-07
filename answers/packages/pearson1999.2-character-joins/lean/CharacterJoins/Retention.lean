module

public import CharacterJoins.Defs

public section

open CharacterJoinsChallenge

namespace CharacterJoins

private theorem mem_cut {A : Type} [DecidableEq A] (pool : Finset A)
    (score : A → ℝ) (cutoff : ℝ) (a : A) :
    a ∈ cutAt pool score cutoff ↔ a ∈ pool ∧ score a ≤ cutoff := by
  classical
  simp [cutAt]

private theorem mem_qualified {A T : Type} [DecidableEq A] [DecidableEq T] (pool : Finset A)
    (topology : A → T) (score : A → ℝ) (cutoff : ℝ) (t : T) :
    t ∈ distinctQualified pool topology score cutoff ↔
      ∃ a ∈ pool, score a ≤ cutoff ∧ topology a = t := by
  simp only [distinctQualified, Finset.mem_image, mem_cut]
  constructor
  · rintro ⟨a, ⟨ha, hs⟩, ht⟩
    exact ⟨a, ha, hs, ht⟩
  · rintro ⟨a, ha, hs, ht⟩
    exact ⟨a, ⟨ha, hs⟩, ht⟩

private theorem exists_retained_not_worse {A : Type} [DecidableEq A]
    (pool kept : Finset A) (score : A → ℝ) (width : ℕ) (hCap : goodCap pool kept score width)
    (hWidth : 0 < width) (a : A) (ha : a ∈ pool) :
    ∃ b ∈ kept, score b ≤ score a := by
  by_cases hk : a ∈ kept
  · exact ⟨a, hk, le_rfl⟩
  · have hcard := hWidth.trans_le (hCap.2 a ha hk)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
    exact ⟨b, (mem_cut _ _ _ _).mp hb⟩

/-- Replacing each realization by a no-worse witness for its topology preserves qualification. -/
theorem distinct_qualification_of_best_realizations {A T : Type}
    [DecidableEq A] [DecidableEq T] (pool best : Finset A)
    (topology : A → T) (score : A → ℝ) (cutoff : ℝ)
    (hsub : best ⊆ pool)
    (hbest : ∀ a ∈ pool, ∃ b ∈ best, topology b = topology a ∧ score b ≤ score a) :
    distinctQualified pool topology score cutoff = distinctQualified best topology score cutoff := by
  ext t
  simp only [mem_qualified]
  constructor
  · rintro ⟨a, ha, hs, rfl⟩
    obtain ⟨b, hb, he, hc⟩ := hbest a ha
    exact ⟨b, hb, hc.trans hs, he⟩
  · rintro ⟨b, hb, hs, he⟩
    exact ⟨b, hsub hb, hs, he⟩

/-- Capping two buckets preserves the clipped count of qualifying distinct joins. -/
theorem capped_buckets_preserve_distinct_join_ranks {A B T : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq T]
    (allLeft keptLeft : Finset A) (allRight keptRight : Finset B)
    (leftScore : A → ℝ) (rightScore : B → ℝ) (topology : A × B → T)
    (jointScore : A × B → ℝ) (width : ℕ) (cutoff : ℝ)
    (hLeft : goodCap allLeft keptLeft leftScore width)
    (hRight : goodCap allRight keptRight rightScore width)
    (hLeftInjective : ∀ r, Function.Injective (fun l => topology (l, r)))
    (hRightInjective : ∀ l, Function.Injective (fun r => topology (l, r)))
    (hMonotone : ∀ l l' r r', leftScore l ≤ leftScore l' → rightScore r ≤ rightScore r' →
      jointScore (l, r) ≤ jointScore (l', r')) :
    min width (distinctQualified (allLeft.product allRight) topology jointScore cutoff).card =
      min width (distinctQualified (keptLeft.product keptRight) topology jointScore cutoff).card := by
  classical
  by_cases hZero : width = 0
  · simp [hZero]
  have hPos : 0 < width := Nat.pos_of_ne_zero hZero
  let all := distinctQualified (allLeft.product allRight) topology jointScore cutoff
  let kept := distinctQualified (keptLeft.product keptRight) topology jointScore cutoff
  have hsub : kept ⊆ all := by
    intro t ht
    obtain ⟨⟨l, r⟩, hp, hcost, he⟩ := (mem_qualified _ _ _ _ _).mp ht
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact (mem_qualified _ _ _ _ _).mpr
      ⟨(l,r), Finset.mem_product.mpr ⟨hLeft.1 hl, hRight.1 hr⟩, hcost, he⟩
  change min width all.card = min width kept.card
  by_cases he : all ⊆ kept
  · rw [Finset.Subset.antisymm he hsub]
  · obtain ⟨t, ht, hnot⟩ := Finset.not_subset.mp he
    obtain ⟨⟨l, r⟩, hp, hcost, htop⟩ := (mem_qualified _ _ _ _ _).mp ht
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    have hlarge : width ≤ kept.card := by
      by_cases hkl : l ∈ keptLeft
      · have hkr : r ∉ keptRight := by
          intro hm
          exact hnot ((mem_qualified _ _ _ _ _).mpr
            ⟨(l,r), Finset.mem_product.mpr ⟨hkl, hm⟩, hcost, htop⟩)
        let choices := cutAt keptRight rightScore (rightScore r)
        have hput : choices.image (fun r' => topology (l, r')) ⊆ kept := by
          intro t' ht'
          obtain ⟨r', hm, rfl⟩ := Finset.mem_image.mp ht'
          obtain ⟨hret, hscore⟩ := (mem_cut _ _ _ _).mp hm
          exact (mem_qualified _ _ _ _ _).mpr
            ⟨(l,r'), Finset.mem_product.mpr ⟨hkl, hret⟩,
              (hMonotone _ _ _ _ le_rfl hscore).trans hcost, rfl⟩
        have hcard := Finset.card_le_card hput
        rw [Finset.card_image_of_injective _ (hRightInjective l)] at hcard
        exact (hRight.2 r hr hkr).trans hcard
      · obtain ⟨r', hkr', hs⟩ := exists_retained_not_worse _ _ _ _ hRight hPos r hr
        let choices := cutAt keptLeft leftScore (leftScore l)
        have hput : choices.image (fun l' => topology (l', r')) ⊆ kept := by
          intro t' ht'
          obtain ⟨l', hm, rfl⟩ := Finset.mem_image.mp ht'
          obtain ⟨hret, hscore⟩ := (mem_cut _ _ _ _).mp hm
          exact (mem_qualified _ _ _ _ _).mpr
            ⟨(l',r'), Finset.mem_product.mpr ⟨hret, hkr'⟩,
              (hMonotone _ _ _ _ hscore hs).trans hcost, rfl⟩
        have hcard := Finset.card_le_card hput
        rw [Finset.card_image_of_injective _ (hLeftInjective r')] at hcard
        exact (hLeft.2 l hl hkl).trans hcard
    rw [min_eq_left (hlarge.trans (Finset.card_le_card hsub)), min_eq_left hlarge]

/-- Merging buckets preserves clipped qualification counts even when they share topologies. -/
theorem capped_union_preserves_distinct_ranks {I T : Type} [DecidableEq T]
    (index : Finset I) (full retained : I → Finset T) (width : ℕ)
    (hsub : ∀ i ∈ index, retained i ⊆ full i)
    (hrank : ∀ i ∈ index, min width (full i).card = min width (retained i).card) :
    min width (index.biUnion full).card = min width (index.biUnion retained).card := by
  have hfull : index.biUnion retained ⊆ index.biUnion full := by
    intro t ht
    obtain ⟨i, hi, ht'⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, hi, hsub i hi ht'⟩
  by_cases hcovered : index.biUnion full ⊆ index.biUnion retained
  · rw [Finset.Subset.antisymm hcovered hfull]
  · obtain ⟨t, ht, hmiss⟩ := Finset.not_subset.mp hcovered
    obtain ⟨i, hi, ht'⟩ := Finset.mem_biUnion.mp ht
    have hmiss' : t ∉ retained i := fun h => hmiss (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
    have hstrict : (retained i).card < (full i).card := by
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_subset_ne).mpr ⟨hsub i hi, fun he => hmiss' (he.symm ▸ ht')⟩
    have hlarge : width ≤ (retained i).card := by
      have hr := hrank i hi
      omega
    have hu : width ≤ (index.biUnion retained).card :=
      hlarge.trans (Finset.card_le_card (fun t h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
    rw [min_eq_left (hu.trans (Finset.card_le_card hfull)), min_eq_left hu]

/-- Uniform one-sided score errors shift qualification thresholds within that error. -/
theorem threshold_shift_of_score_bound {T : Type} [DecidableEq T]
    (pool : Finset T) (coarse fine : T → ℝ) (cutoff error : ℝ)
    (h : ∀ t ∈ pool, coarse t ≤ fine t ∧ fine t ≤ coarse t + error) :
    cutAt pool fine cutoff ⊆ cutAt pool coarse cutoff ∧
      cutAt pool coarse cutoff ⊆ cutAt pool fine (cutoff + error) := by
  constructor
  · intro t ht
    obtain ⟨hm, hs⟩ := (mem_cut _ _ _ _).mp ht
    exact (mem_cut _ _ _ _).mpr ⟨hm, (h t hm).1.trans hs⟩
  · intro t ht
    obtain ⟨hm, hs⟩ := (mem_cut _ _ _ _).mp ht
    exact (mem_cut _ _ _ _).mpr ⟨hm, (h t hm).2.trans (add_le_add_left hs _)⟩

end CharacterJoins
