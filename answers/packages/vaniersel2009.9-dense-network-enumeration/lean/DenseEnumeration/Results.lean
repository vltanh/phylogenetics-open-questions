module
public import DenseEnumeration.Clusters
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration

open Finset

private abbrev Covers (A : Taxa) (P : Profile) :=
  ∀ q ∈ A.powersetCard 3, ∃ x ∈ q, (q,x) ∈ P

private theorem sn_mem {P : Profile} {A C : Taxa} : C ∈ sn P A ↔ closed P A C := by
  classical
  simp only [sn, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

private theorem laminar_of_covers (A : Taxa) (P : Profile) (hd : Covers A P) (C D : Taxa)
    (hc : C ∈ sn P A) (he : D ∈ sn P A) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  have hc := sn_mem.mp hc
  have he := sn_mem.mp he
  by_contra! h
  obtain ⟨z, hzC, hzD⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨x, hxC, hxD⟩ := Finset.not_subset.mp h.2.1
  obtain ⟨y, hyD, hyC⟩ := Finset.not_subset.mp h.2.2
  have hxy : x ≠ y := by rintro rfl; exact hxD hyD
  have hxz : x ≠ z := by rintro rfl; exact hxD hzD
  have hyz : y ≠ z := by rintro rfl; exact hyC hzC
  let q : Taxa := {x, y, z}
  have hqA : q ⊆ A := by
    intro a ha
    simp only [q, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hc.1 hxC
    · exact he.1 hyD
    · exact hc.1 hzC
  have hqcard : q.card = 3 := by simp [q, hxy, hxz, hyz, card_insert_of_notMem]
  obtain ⟨o, ho, ht⟩ := hd q (mem_powersetCard.mpr ⟨hqA,hqcard⟩)
  have hC : q ∩ C = {x,z} := by
    ext a
    simp [q]
    grind
  have hD : q ∩ D = {y,z} := by
    ext a
    simp [q]
    grind
  have hoC : o ∉ C := hc.2 (q,o) ht hqA (by simp [hC, hxz, card_insert_of_notMem])
  have hoD : o ∉ D := he.2 (q,o) ht hqA (by simp [hD, hyz, card_insert_of_notMem])
  simp only [q, mem_insert, mem_singleton] at ho
  rcases ho with rfl | rfl | rfl
  · exact hoC hxC
  · exact hoD hyD
  · exact hoC hzC

theorem laminar (A : Taxa) (P : Profile) (hd : dense A P) (C D : Taxa)
    (hc : C ∈ sn P A) (he : D ∈ sn P A) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C :=
  laminar_of_covers A P hd.2 C D hc he

private theorem hierarchy_card (A : Taxa) :
    ∀ F : Finset Taxa, A.Nonempty →
      (∀ C ∈ F, C.Nonempty ∧ C ⊆ A) →
      (∀ C ∈ F, ∀ D ∈ F, Disjoint C D ∨ C ⊆ D ∨ D ⊆ C) →
      F.card + 1 ≤ 2 * A.card := by
  classical
  induction A using (measure (fun S : Taxa => S.card)).wf.induction with
  | h A ih =>
    intro F hA inside nested
    let proper := F.erase A
    let maximal := proper.filter (fun B => ∀ C ∈ proper, B ⊆ C → C = B)
    let below (B : Taxa) := proper.filter (fun C => C ⊆ B)
    have top_proper (B : Taxa) (hB : B ∈ maximal) : B ⊂ A := by
      have hm := Finset.mem_erase.mp (Finset.mem_filter.mp hB).1
      exact (ssubset_iff_subset_ne).2 ⟨(inside B hm.2).2, hm.1⟩
    have cover : proper ⊆ maximal.biUnion below := by
      intro C hC
      let supers := proper.filter (fun B => C ⊆ B)
      have hSup : supers.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Subset.rfl⟩⟩
      obtain ⟨B, hB, hMax⟩ := Finset.exists_max_image supers Finset.card hSup
      obtain ⟨hB', hCB⟩ := Finset.mem_filter.mp hB
      have hBM : B ∈ maximal := by
        apply Finset.mem_filter.mpr
        refine ⟨hB', ?_⟩
        intro D hD hBD
        have hDS : D ∈ supers := Finset.mem_filter.mpr ⟨hD, hCB.trans hBD⟩
        exact (Finset.eq_of_subset_of_card_le hBD (hMax D hDS)).symm
      exact Finset.mem_biUnion.mpr ⟨B, hBM, Finset.mem_filter.mpr ⟨hC, hCB⟩⟩
    have disjoint_children : (maximal : Set Taxa).PairwiseDisjoint id := by
      intro C hC D hD hne
      obtain ⟨hCP, hCM⟩ := Finset.mem_filter.mp hC
      obtain ⟨hDP, hDM⟩ := Finset.mem_filter.mp hD
      rcases nested C (Finset.mem_of_mem_erase hCP) D (Finset.mem_of_mem_erase hDP) with h | h | h
      · exact h
      · exact (hne (hCM D hDP h).symm).elim
      · exact (hne (hDM C hCP h)).elim
    have hUnion : ∑ B ∈ maximal, B.card ≤ A.card := by
      have hcard := Finset.card_biUnion disjoint_children
      simp only [id_eq] at hcard
      rw [← hcard]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      exact (top_proper B hB).le hxB
    have hFamily : F.card ≤ 1 + ∑ B ∈ maximal, (below B).card := by
      have hsplit : F.card ≤ proper.card + 1 := by
        by_cases hmem : A ∈ F
        · exact le_of_eq (Finset.card_erase_add_one hmem).symm
        · simp [proper, Finset.erase_eq_of_notMem hmem]
      have hCover := (Finset.card_le_card cover).trans Finset.card_biUnion_le
      omega
    have hBelow (B : Taxa) (hB : B ∈ maximal) : (below B).card + 1 ≤ 2 * B.card := by
      have hBP := (Finset.mem_filter.mp hB).1
      exact ih B (Finset.card_lt_card (top_proper B hB)) (below B)
        (inside B (Finset.mem_of_mem_erase hBP)).1
        (fun C hC => ⟨(inside C (Finset.mem_of_mem_erase (Finset.mem_filter.mp hC).1)).1,
          (Finset.mem_filter.mp hC).2⟩)
        (fun C hC D hD => nested C
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hC).1) D
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hD).1))
    by_cases htwo : 2 ≤ maximal.card
    · have hSum := Finset.sum_le_sum (fun B hB => hBelow B hB)
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hSum
      rw [← Finset.mul_sum] at hSum
      omega
    by_cases hzero : maximal.card = 0
    · have hp := hA.card_pos
      have hm := Finset.card_eq_zero.mp hzero
      simp [hm] at hFamily
      omega
    · have hone : maximal.card = 1 := by omega
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hone
      have hmem : B ∈ maximal := by simp [hB]
      have hcard := Finset.card_lt_card (top_proper B hmem)
      have hbelow := hBelow B hmem
      simp [hB] at hFamily
      omega

private theorem sn_count_of_covers (A : Taxa) (P : Profile) (hd : Covers A P) (hn : A.Nonempty) :
    (sn P A).card ≤ 2 * A.card := by
  classical
  have hEmpty : ∅ ∈ sn P A := sn_mem.mpr ⟨empty_subset _, by simp⟩
  have hbound := hierarchy_card A ((sn P A).erase ∅) hn
    (fun C hC => ⟨ne_empty_iff_nonempty.mp (mem_erase.mp hC).1,
      (sn_mem.mp (mem_of_mem_erase hC)).1⟩)
    (fun C hC D hD => laminar_of_covers A P hd C D (mem_of_mem_erase hC) (mem_of_mem_erase hD))
  rwa [Finset.card_erase_add_one hEmpty] at hbound

theorem sn_count (A : Taxa) (P : Profile) (hd : dense A P) (hn : A.Nonempty) :
    (sn P A).card ≤ 2*A.card :=
  sn_count_of_covers A P hd.2 hn

theorem sn_count_total (A : Taxa) (P : Profile)
    (hd : ∀ q ∈ A.powersetCard 3, ∃ x ∈ q, (q,x) ∈ P) :
    (sn P A).card ≤ 2 * A.card + 1 := by
  classical
  by_cases hn : A.Nonempty
  · exact (sn_count_of_covers A P hd hn).trans (Nat.le_succ _)
  · have hA : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst A
    simp only [sn, Finset.powerset_empty, Finset.card_empty, mul_zero, zero_add]
    exact (Finset.card_filter_le _ _).trans (by simp)

private theorem covers_subset {A B : Taxa} {P : Profile}
    (hd : Covers A P) (hBA : B ⊆ A) : Covers B P := by
  intro q hq
  obtain ⟨hqB,hcard⟩ := mem_powersetCard.mp hq
  exact hd q (mem_powersetCard.mpr ⟨hqB.trans hBA,hcard⟩)

theorem home_choice_bound (S : Taxa) (P : Profile) (r : Nat) (hd : dense S P) :
    (homeChoices P r S).card ≤ (2*S.card+1)^r := by
  classical
  have bound (A : Taxa) (hA : Covers A P) :
      (homeChoices P r A).card ≤ (2*A.card+1)^r := by
    induction r generalizing A with
    | zero => simp [homeChoices]
    | succ r ih =>
      rw [homeChoices]
      calc
        _ ≤ ∑ B ∈ sn P A, (homeChoices P r (A \ B)).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
        _ ≤ ∑ _B ∈ sn P A, (2 * A.card + 1)^r := by
          apply Finset.sum_le_sum
          intro B _
          have hBA : A \ B ⊆ A := Finset.sdiff_subset
          exact (ih _ (covers_subset hA hBA)).trans
            (Nat.pow_le_pow_left (by have := Finset.card_le_card hBA; omega) r)
        _ = (sn P A).card * (2*A.card+1)^r := by simp
        _ ≤ (2*A.card+1)^(r+1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ (sn_count_total A P hA)
  exact bound S hd.2

theorem side_candidates (A : Taxa) (P : Profile) (hd : dense A P) :
    (differences P A).card ≤ (2*A.card+1)^2 := by
  classical
  unfold differences
  calc
    _ ≤ ((sn P A ×ˢ sn P A).filter (fun uv => uv.2 ⊆ uv.1)).card :=
      Finset.card_image_le
    _ ≤ (sn P A ×ˢ sn P A).card := Finset.card_filter_le _ _
    _ = ((sn P A).card)^2 := by simp [pow_two]
    _ ≤ (2*A.card+1)^2 := Nat.pow_le_pow_left (sn_count_total A P hd.2) 2


theorem generating_pair (A : Taxa) (P : Profile) (hd : dense A P)
    (C : Taxa) (hc : C ∈ sn P A) (hn : 1 < C.card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ D ∈ sn P A, x ∈ D → y ∈ D → C ⊆ D := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card from by omega)
  let R := (sn P A).filter (fun D => x ∈ D ∧ D ⊂ C)
  have s : {x} ∈ sn P A := by
    apply sn_mem.mpr
    refine ⟨singleton_subset_iff.mpr ((sn_mem.mp hc).1 hx), ?_⟩
    intro t _ _ eq
    have le := card_le_card (inter_subset_right (s₁ := t.1) (s₂ := {x}))
    rw [card_singleton] at le
    omega
  have r : R.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨s,mem_singleton_self _,singleton_subset_iff.mpr hx,?_⟩⟩
    intro h
    have le := card_le_card h
    rw [card_singleton] at le
    omega
  obtain ⟨B,b,mx⟩ := exists_max_image R card r
  obtain ⟨hb,xb,sub⟩ := mem_filter.mp b
  obtain ⟨y,hy,yb⟩ := not_subset.mp sub.2
  refine ⟨x,hx,y,hy,fun e => yb (e ▸ xb),?_⟩
  intro D hd' xd yd
  rcases laminar A P hd C D hc hd' with h | h | h
  · exact (disjoint_left.mp h hx xd).elim
  · exact h
  by_contra ne
  have md := mx D (mem_filter.mpr ⟨hd',xd,h,ne⟩)
  rcases laminar A P hd B D hb hd' with h | h | h
  · exact disjoint_left.mp h xb xd
  · exact (not_le.mpr (card_lt_card (show B ⊂ D from ⟨h,fun j => yb (j yd)⟩))) md
  exact yb (h yd)

end DenseEnumeration
