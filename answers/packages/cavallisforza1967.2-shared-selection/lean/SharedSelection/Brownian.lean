module

public import SharedSelection.Defs

public section

open scoped BigOperators

namespace SharedSelection

noncomputable section

variable {n : ℕ}

private def ancestors (T : RootedTopology n) (C : Clade n) : Finset (Clade n) :=
  T.clades.filter (C ⊆ ·)

private def depth (T : RootedTopology n) (b : Lengths n) (C : Clade n) : ℝ :=
  ∑ D ∈ ancestors T C, b D

private def common (T : RootedTopology n) (i j : Fin n) : Finset (Clade n) :=
  T.clades.filter fun D => i ∈ D ∧ j ∈ D

private theorem brownian_eq (T : RootedTopology n) (b : Lengths n) (i j : Fin n) :
    brownian T b i j = ∑ D ∈ common T i j, b D := by
  unfold brownian common
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [indicator, hi, hj]

theorem brownian_nonnegative (T : RootedTopology n) (b : Lengths n)
    (hb : ∀ C ∈ T.clades, 0 < b C) (i j : Fin n) : 0 ≤ brownian T b i j := by
  rw [brownian_eq]
  exact Finset.sum_nonneg fun D hD => (hb D (Finset.mem_filter.mp hD).1).le

private theorem depth_pos (T : RootedTopology n) (b : Lengths n)
    (hb : ∀ C ∈ T.clades, 0 < b C) {C : Clade n} (hC : C ∈ T.clades) :
    0 < depth T b C := by
  have h : C ∈ ancestors T C := Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩
  exact (hb C hC).trans_le
    (Finset.single_le_sum (fun D hD => (hb D (Finset.mem_filter.mp hD).1).le) h)

private theorem nested (T : RootedTopology n) {C D : Clade n} (hC : C ∈ T.clades)
    (hD : D ∈ T.clades) {i : Fin n} (hi : i ∈ C) (hi' : i ∈ D) :
    C ⊆ D ∨ D ⊆ C := by
  rcases T.laminar C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Finset.disjoint_left.mp h hi hi').elim

private theorem threshold (T : RootedTopology n) (b : Lengths n)
    (hb : ∀ C ∈ T.clades, 0 < b C) {C : Clade n}
    (hC : C ∈ T.clades) {i : Fin n} (hi : i ∈ C) (j : Fin n) :
    j ∈ C ↔ depth T b C ≤ brownian T b i j := by
  rw [brownian_eq]
  constructor
  · intro hj
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro D hD
      obtain ⟨hDT, hsub⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨hDT, hsub hi, hsub hj⟩
    · intro D hD _
      exact (hb D (Finset.mem_filter.mp hD).1).le
  · intro hle
    by_contra hj
    have hs : common T i j ⊆ ancestors T C := by
      intro D hD
      obtain ⟨hDT, hDi, hDj⟩ := Finset.mem_filter.mp hD
      have hsub := (nested T hC hDT hi hDi).resolve_right (fun hs => hj (hs hDj))
      exact Finset.mem_filter.mpr ⟨hDT, hsub⟩
    have hC_in : C ∈ ancestors T C := Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩
    have hC_out : C ∉ common T i j := fun h => hj ((Finset.mem_filter.mp h).2.2)
    exact (not_lt_of_ge hle)
      (Finset.sum_lt_sum_of_subset hs hC_in hC_out (hb C hC)
        (fun D hD _ => (hb D (Finset.mem_filter.mp hD).1).le))

private theorem shared_clade (T : RootedTopology n) (b : Lengths n)
    {i j : Fin n} (positive : 0 < brownian T b i j) :
    ∃ C ∈ T.clades, i ∈ C ∧ j ∈ C ∧ depth T b C = brownian T b i j := by
  rw [brownian_eq] at positive ⊢
  have hn : (common T i j).Nonempty := by
    by_contra he
    have he' : common T i j = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [he'] at positive
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (common T i j) Finset.card hn
  obtain ⟨hCT, hi, hj⟩ := Finset.mem_filter.mp hC
  refine ⟨C, hCT, hi, hj, ?_⟩
  have heq : ancestors T C = common T i j := by
    ext D
    simp only [ancestors, Finset.mem_filter] at ⊢
    constructor
    · rintro ⟨hDT, hs⟩
      exact Finset.mem_filter.mpr ⟨hDT, hs hi, hs hj⟩
    · intro hD
      obtain ⟨hDT, hDi, _⟩ := Finset.mem_filter.mp hD
      refine ⟨hDT, (nested T hCT hDT hi hDi).elim id (fun hs => ?_)⟩
      exact (Finset.eq_of_subset_of_card_le hs (hmin D hD)) ▸ Finset.Subset.rfl
  simp [depth, heq]

private theorem clades_subset (T U : RootedTopology n) (b b' : Lengths n)
    (hb : ∀ C ∈ T.clades, 0 < b C) (hb' : ∀ C ∈ U.clades, 0 < b' C)
    (heq : brownian T b = brownian U b') : T.clades ⊆ U.clades := by
  intro C hC
  obtain ⟨i, hi⟩ := T.nonempty C hC
  let candidates := U.clades.filter fun D => i ∈ D ∧ depth T b C ≤ depth U b' D
  have hs := depth_pos T b hb hC
  have exists_for (j : Fin n) (hj : j ∈ C) : ∃ D ∈ candidates, j ∈ D := by
    have h := (threshold T b hb hC hi j).mp hj
    rw [heq] at h
    obtain ⟨D, hD, hDi, hDj, hde⟩ := shared_clade U b' (hs.trans_le h)
    exact ⟨D, Finset.mem_filter.mpr ⟨hD, hDi, hde.symm ▸ h⟩, hDj⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image candidates Finset.card
    (let ⟨E, hE, _⟩ := exists_for i hi; ⟨E, hE⟩)
  obtain ⟨hDU, hDi, hDs⟩ := Finset.mem_filter.mp hD
  have hEq : C = D := by
    ext j
    constructor
    · intro hj
      obtain ⟨E, hE, hEj⟩ := exists_for j hj
      obtain ⟨hEU, hEi, _⟩ := Finset.mem_filter.mp hE
      have heD := (nested U hEU hDU hEi hDi).elim id (fun h =>
        (Finset.eq_of_subset_of_card_le h (hmax E hE)) ▸ Finset.Subset.rfl)
      exact heD hEj
    · intro hj
      apply (threshold T b hb hC hi j).mpr
      rw [heq]
      exact hDs.trans ((threshold U b' hb' hDU hDi j).mp hj)
  rwa [hEq]

private theorem across_partition (T : RootedTopology n) {A B C : Clade n}
    (hA : A ∈ T.clades) (hB : B ∈ T.clades) (hd : Disjoint A B) (hu : A ∪ B = C)
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ B) :
    common T i j = ancestors T C := by
  ext D
  simp only [common, ancestors, Finset.mem_filter]
  constructor
  · rintro ⟨hD, hDi, hDj⟩
    have h₁ := (nested T hA hD hi hDi).resolve_right
      (fun h => Finset.disjoint_left.mp hd (h hDj) hj)
    have h₂ := (nested T hB hD hj hDj).resolve_right
      (fun h => Finset.disjoint_left.mp hd hi (h hDi))
    exact ⟨hD, hu ▸ Finset.union_subset h₁ h₂⟩
  · rintro ⟨hD, hsub⟩
    have h := hu.symm ▸ hsub
    exact ⟨hD, h (Finset.mem_union_left _ hi), h (Finset.mem_union_right _ hj)⟩

private theorem depth_attained (T : RootedTopology n) (b : Lengths n) {C : Clade n}
    (hC : C ∈ T.clades) {i : Fin n} (hi : i ∈ C) :
    ∃ j ∈ C, depth T b C = brownian T b i j := by
  by_cases h : 1 < C.card
  · obtain ⟨A, hA, B, hB, hd, hu⟩ := T.binary C (Finset.mem_insert_of_mem hC) h
    have hi' := Finset.mem_union.mp (hu.symm ▸ hi)
    rcases hi' with hi' | hi'
    · obtain ⟨j, hj⟩ := T.nonempty B hB
      refine ⟨j, hu ▸ (Finset.mem_union_right A hj), ?_⟩
      rw [brownian_eq, across_partition T hA hB hd hu hi' hj]
      rfl
    · obtain ⟨j, hj⟩ := T.nonempty A hA
      refine ⟨j, hu ▸ (Finset.mem_union_left B hj), ?_⟩
      rw [brownian_eq, across_partition T hB hA hd.symm ((Finset.union_comm _ _).trans hu) hi' hj]
      rfl
  · have hs : C = {i} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
      simpa using Nat.le_of_not_gt h
    refine ⟨i, hi, ?_⟩
    simp only [hs, brownian_eq, depth, ancestors, common, Finset.singleton_subset_iff, and_self]

theorem root_zero {n : ℕ} (hn : 2 ≤ n) (T : RootedTopology n) (b : Lengths n) :
    ∃ i j : Fin n, i ≠ j ∧ brownian T b i j = 0 := by
  obtain ⟨A, hA, B, hB, hd, hu⟩ := T.binary Finset.univ (Finset.mem_insert_self _ _) (by simp; omega)
  obtain ⟨i, hi⟩ := T.nonempty A hA
  obtain ⟨j, hj⟩ := T.nonempty B hB
  refine ⟨i, j, fun he => Finset.disjoint_left.mp hd (he ▸ hi) hj, ?_⟩
  rw [brownian_eq, across_partition T hA hB hd hu hi hj]
  have he : ancestors T Finset.univ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨hCT, hsub⟩ := Finset.mem_filter.mp hC
    exact T.proper C hCT (Finset.univ_subset_iff.mp hsub)
  simp [he]

theorem brownian_recovers_tree {n : ℕ} (_hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (_hc : isClock T b) (_hc' : isClock U b')
    (hb : ∀ C ∈ T.clades, 0 < b C) (hb' : ∀ C ∈ U.clades, 0 < b' C)
    (heq : brownian T b = brownian U b') : sameTree T U b b' := by
  have ht := Finset.Subset.antisymm (clades_subset T U b b' hb hb' heq)
    (clades_subset U T b' b hb' hb heq.symm)
  have hdepth (C : Clade n) (hC : C ∈ T.clades) : depth T b C = depth U b' C := by
    have hC' : C ∈ U.clades := ht ▸ hC
    obtain ⟨i, hi⟩ := T.nonempty C hC
    obtain ⟨j, hj, hjd⟩ := depth_attained T b hC hi
    obtain ⟨k, hk, hkd⟩ := depth_attained U b' hC' hi
    apply le_antisymm
    · rw [hkd, ← heq]
      exact (threshold T b hb hC hi k).mp hk
    · rw [hjd, heq]
      exact (threshold U b' hb' hC' hi j).mp hj
  refine ⟨ht, ?_⟩
  have lengths (d : ℕ) : ∀ C ∈ T.clades, n - C.card = d → b C = b' C := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro C hC hd
      have hcA : C ∈ ancestors T C := Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩
      have hS : ancestors U C = ancestors T C := by simp [ancestors, ht]
      have hm := hdepth C hC
      unfold depth at hm
      rw [hS, ← Finset.sum_erase_add _ _ hcA, ← Finset.sum_erase_add _ _ hcA] at hm
      have hr : (∑ D ∈ (ancestors T C).erase C, b D) =
          ∑ D ∈ (ancestors T C).erase C, b' D := by
        apply Finset.sum_congr rfl
        intro D hD
        obtain ⟨hDC, hD⟩ := Finset.mem_erase.mp hD
        obtain ⟨hDT, hs⟩ := Finset.mem_filter.mp hD
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm hDC⟩)
        have hcard := Finset.card_le_univ D
        simp only [Fintype.card_fin] at hcard
        exact ih (n - D.card) (by omega) D hDT rfl
      linarith
  exact fun C hC => lengths _ C hC rfl

end

end SharedSelection
