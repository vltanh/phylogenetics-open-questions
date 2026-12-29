module

public import OneComponentNormal.CountingDefs
public import OneComponentNormal.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Powerset

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

@[simp] theorem mem_singleMarks (M : Multiset ℕ) (x : ℕ) :
    x ∈ singleMarks M ↔ M.count x = 1 := by
  simp only [singleMarks, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨And.right, fun h => ⟨Multiset.count_pos.mp (by omega), h⟩⟩

@[simp] theorem mem_markSplits (M B : Multiset ℕ) : B ∈ markSplits M ↔ B ≤ M := by
  simp [markSplits]

@[simp] theorem mem_leafSplits (U A : Finset ℕ) :
    A ∈ leafSplits U ↔ A ⊆ U ∧ (U \ A).Nonempty ∧ ∃ a ∈ A, ∀ b ∈ U \ A, a < b := by
  simp [leafSplits]

/-- `lem:objects` Arbitrary finite mark multiplicities have the same exhaustive specification. -/
theorem mem_profileObjects_iff (U : Finset ℕ) (M : Multiset ℕ) (t : Core) :
    t ∈ profileObjects U M ↔ Profile U M t := by
  simp only [profileObjects, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨(mem_universe_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩, h⟩
    · have hs := size_formula t
      rw [h.1, h.2.1] at hs
      simp only [Finset.card_val] at hs
      exact (height_le_size t).trans (by omega)
    · simp [h.1]
    · simp [h.2.1]

theorem minLeaf_le {t : Core} {x : ℕ} (hx : x ∈ t.leaves) : t.minLeaf ≤ x := by
  induction t with
  | leaf a =>
    have : x = a := by simpa using hx
    subst x
    exact le_rfl
  | mark r t ih => exact ih hx
  | fork t u iht ihu =>
    rcases Multiset.mem_add.mp hx with ht | hu
    · exact (min_le_left ..).trans (iht ht)
    · exact (min_le_right ..).trans (ihu hu)

theorem profile_mark_iff (U : Finset ℕ) (M : Multiset ℕ) (x : ℕ) (t : Core) :
    Profile U M (mark x t) ↔ x ∈ singleMarks M ∧ Profile U (M.erase x) t := by
  simp only [Profile, leaves_mark, marks_mark, Normal, Canonical, mem_singleMarks]
  constructor
  · rintro ⟨hl, hm, ⟨hx, hn⟩, hc⟩
    have he : M.erase x = t.marks := by rw [← hm]; simp
    refine ⟨?_, hl, he.symm, hn, hc⟩
    rw [← hm]
    simp [Multiset.count_eq_zero.mpr hx]
  · rintro ⟨hx, hl, hm, hn, hc⟩
    have hmem : x ∈ M := Multiset.count_pos.mp (by omega)
    refine ⟨hl, ?_, ⟨?_, hn⟩, hc⟩
    · rw [hm]
      exact Multiset.cons_erase hmem
    · rw [hm]
      apply Multiset.count_eq_zero.mp
      simp [hx]

/-- Every valid fork has exactly one ordered leaf split and mark submultiset. -/
theorem profile_fork_iff (U : Finset ℕ) (M : Multiset ℕ) (t u : Core) :
    Profile U M (fork t u) ↔
      ∃ A ∈ leafSplits U, ∃ B ∈ markSplits M,
        Profile A B t ∧ Profile (U \ A) (M - B) u := by
  constructor
  · rintro ⟨hl, hm, hn, hc⟩
    have htl : t.leaves.Nodup := Multiset.nodup_of_le (Multiset.le_add_right _ _) (hl ▸ U.nodup)
    let A : Finset ℕ := ⟨t.leaves, htl⟩
    have hA : A ⊆ U := by
      intro a ha
      have : a ∈ t.leaves + u.leaves := Multiset.mem_add.mpr (Or.inl ha)
      change a ∈ U.val
      rw [← hl]
      exact this
    have hu : u.leaves = (U \ A).val := by
      apply add_left_cancel (a := A.val)
      rw [Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.mpr hA)]
      exact hl
    have hsplit : A ∈ leafSplits U := by
      apply (mem_leafSplits U A).mpr
      refine ⟨hA, ⟨u.minLeaf, ?_⟩, t.minLeaf, minLeaf_mem t, ?_⟩
      · change u.minLeaf ∈ (U \ A).val
        rw [← hu]
        exact minLeaf_mem u
      · intro b hb
        have hub : b ∈ u.leaves := by
          rw [hu]
          exact hb
        exact hc.1.trans_le (minLeaf_le hub)
    refine ⟨A, hsplit, t.marks, (mem_markSplits M t.marks).mpr ?_, ?_, ?_⟩
    · rw [← hm]; exact Multiset.le_add_right _ _
    · exact ⟨rfl, rfl, hn.1, hc.2.1⟩
    · refine ⟨hu, ?_, hn.2, hc.2.2⟩
      rw [← hm, marks_fork, add_comm t.marks u.marks, Multiset.add_sub_cancel_right]
  · rintro ⟨A, hA, B, hB, ht, hu⟩
    rcases (mem_leafSplits U A).mp hA with ⟨hAU, _, a, ha, ham⟩
    have htmin : t.minLeaf ≤ a := minLeaf_le (by simpa [ht.1] using ha)
    have humem : u.minLeaf ∈ U \ A := by
      change u.minLeaf ∈ (U \ A).val
      rw [← hu.1]
      exact minLeaf_mem u
    refine ⟨?_, ?_, ⟨ht.2.2.1, hu.2.2.1⟩, ?_, ht.2.2.2, hu.2.2.2⟩
    · simp only [leaves_fork, ht.1, hu.1, Finset.sdiff_val]
      exact add_tsub_cancel_of_le (Finset.val_le_iff.mpr hAU)
    · simp only [marks_fork, ht.2.1, hu.2.1]
      exact add_tsub_cancel_of_le ((mem_markSplits M B).mp hB)
    · exact htmin.trans_lt (ham _ humem)

/-- Disjoint root decomposition, valid for arbitrary endpoint multiplicities. -/
theorem profileObjects_decomposition (U : Finset ℕ) (M : Multiset ℕ) :
    profileObjects U M = rootLeaves U M ∪ rootMarks U M ∪ rootForks U M := by
  ext t
  rw [mem_profileObjects_iff]
  cases t with
  | leaf x =>
    simp [rootLeaves, rootMarks, rootForks, Profile, Normal, Canonical,
      Finset.ext_iff, eq_comm, and_assoc]
    intro h _
    exact (h x).mpr rfl
  | mark x t =>
    simp only [rootLeaves, rootMarks, rootForks, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, mark.injEq, and_assoc]
    rw [profile_mark_iff]
    simp [mem_profileObjects_iff]
  | fork t u =>
    simp only [rootLeaves, rootMarks, rootForks, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, fork.injEq, and_assoc]
    rw [profile_fork_iff]
    simp [mem_profileObjects_iff, Prod.exists]

@[simp] theorem card_rootLeaves (U : Finset ℕ) (M : Multiset ℕ) :
    (rootLeaves U M).card = if U.card = 1 ∧ M = 0 then 1 else 0 := by
  by_cases hU : U.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hU
    by_cases hM : M = 0 <;> simp [rootLeaves, hM, Finset.filter_singleton]
  · have hn : ∀ x, U ≠ {x} := by
      intro x h
      apply hU
      simp [h]
    simp [rootLeaves, hn, hU]

theorem card_rootMarks (U : Finset ℕ) (M : Multiset ℕ) :
    (rootMarks U M).card = ∑ x ∈ singleMarks M, profileCount U (M.erase x) := by
  unfold rootMarks
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Finset.card_image_of_injective _ (fun _ _ h => (mark.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ht
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hu
    exact hxy (mark.inj (ha.trans hb.symm)).1

theorem card_rootForks (U : Finset ℕ) (M : Multiset ℕ) :
    (rootForks U M).card = ∑ p ∈ leafSplits U ×ˢ markSplits M,
      profileCount p.1 p.2 * profileCount (U \ p.1) (M - p.2) := by
  unfold rootForks
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_image_of_injective _ (fun a b h => Prod.ext (fork.inj h).1 (fork.inj h).2)]
    exact Finset.card_product _ _
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp hu
    have he : a.1 = b.1 := (fork.inj (hat.trans hbt.symm)).1
    have hpa := (mem_profileObjects_iff _ _ _).mp (Finset.mem_product.mp ha).1
    have hqb := (mem_profileObjects_iff _ _ _).mp (Finset.mem_product.mp hb).1
    apply hpq
    apply Prod.ext
    · apply Finset.val_injective
      exact hpa.1.symm.trans ((congrArg leaves he).trans hqb.1)
    · exact hpa.2.1.symm.trans ((congrArg marks he).trans hqb.2.1)

/-- `thm:labelled` Decomposition at the root counts every distinct submultiset once. -/
theorem profileCount_recurrence (U : Finset ℕ) (M : Multiset ℕ) :
    profileCount U M = (if U.card = 1 ∧ M = 0 then 1 else 0) +
      ∑ x ∈ singleMarks M, profileCount U (M.erase x) +
      ∑ p ∈ leafSplits U ×ˢ markSplits M,
        profileCount p.1 p.2 * profileCount (U \ p.1) (M - p.2) := by
  have hlm : Disjoint (rootLeaves U M) (rootMarks U M) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    cases t <;> simp_all [rootLeaves, rootMarks]
  have hlf : Disjoint (rootLeaves U M) (rootForks U M) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    cases t <;> simp_all [rootLeaves, rootForks]
  have hmf : Disjoint (rootMarks U M) (rootForks U M) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    cases t <;> simp_all [rootMarks, rootForks]
  unfold profileCount
  rw [profileObjects_decomposition, Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨hlf, hmf⟩),
    Finset.card_union_of_disjoint hlm, card_rootLeaves, card_rootMarks, card_rootForks]
  rfl

@[simp] theorem profileCount_empty (M : Multiset ℕ) : profileCount ∅ M = 0 := by
  have h : profileObjects ∅ M = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hl := ((mem_profileObjects_iff _ _ _).mp ht).1
    exact leaves_nonempty t hl
  simp [profileCount, h]

/-- `thm:evaluator` The labelled recursion is exact at sufficient fuel. -/
theorem countDP_eq_profileCount (n : ℕ) (U : Finset ℕ) (M : Multiset ℕ)
    (h : 2 * U.card + M.card ≤ n) : countDP n U M = profileCount U M := by
  induction n generalizing U M with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [countDP, hU]
  | succ n ih =>
    rw [countDP, profileCount_recurrence]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro x hx
      apply ih
      have hxM : x ∈ M := Multiset.count_pos.mp (by rw [(mem_singleMarks M x).mp hx]; omega)
      have he := Multiset.card_erase_add_one hxM
      omega
    · apply Finset.sum_congr rfl
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
      rcases (mem_leafSplits U p.1).mp hA with ⟨hAU, hright, a, ha, _⟩
      have hleft : 0 < p.1.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hright' : 0 < (U \ p.1).card := Finset.card_pos.mpr hright
      have hle := Finset.card_le_card hAU
      have hdiff : (U \ p.1).card = U.card - p.1.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAU]
      have hb := Multiset.card_le_card ((mem_markSplits M p.2).mp hB)
      have hc := Multiset.card_le_card (Multiset.sub_le_self M p.2)
      rw [ih _ _ (by omega), ih _ _ (by omega)]

/-- `thm:evaluator` The completed labelled count requires no core enumeration. -/
theorem exactCount_eq_count (U D : Finset ℕ) : exactCount U D = count U ∅ D := by
  unfold exactCount
  rw [countDP_eq_profileCount _ _ _ (by simp; omega)]
  unfold profileCount count
  congr 1
  ext t
  rw [mem_profileObjects_iff, mem_objects_iff]
  simp [Profile, Matches]

/-- The independent all-taxon count is a sum of disjoint fixed-role counts. -/
theorem networkCount_eq_sum (X : Finset ℕ) (k : ℕ) :
    networkCount X k = ∑ D ∈ X.powersetCard k, count (X \ D) ∅ D := by
  unfold networkCount networkObjects
  rw [Finset.card_biUnion]
  · rfl
  · intro D hD E hE hDE
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have ht' := (mem_objects_iff _ _ _ _).mp ht
    have hu' := (mem_objects_iff _ _ _ _).mp hu
    have he : X \ D = X \ E := Finset.val_injective (ht'.1.symm.trans hu'.1)
    apply hDE
    have h := congrArg (fun A => X \ A) he
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hD).1,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hE).1] using h

/-- `thm:evaluator` Complementary role assignments give the all-taxon evaluator. -/
theorem networkCountDP_correct (X : Finset ℕ) (k : ℕ) :
    networkCountDP X k = networkCount X k := by
  rw [networkCount_eq_sum]
  unfold networkCountDP
  apply Finset.sum_congr rfl
  intro D hD
  exact exactCount_eq_count _ _

end OneComponentNormal.Core
