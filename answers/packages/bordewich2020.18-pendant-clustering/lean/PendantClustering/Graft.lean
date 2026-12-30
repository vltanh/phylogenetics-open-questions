module

public import PendantClustering.Certificates
public import PendantClustering.Laminar

@[expose] public section
namespace PendantClustering
open Finset
open scoped Classical

private theorem Tree.singleton_clade (t : Tree) {x : ℕ} (hx : x ∈ t.labels) :
    {x} ∈ t.clades := by
  induction t with
  | leaf a =>
    have h := mem_singleton.mp hx
    subst x
    exact mem_singleton_self _
  | fork a b ia ib =>
    change x ∈ a.labels ∪ b.labels at hx
    simp only [Tree.clades, mem_insert, mem_union]
    exact (mem_union.mp hx).elim (fun hx => Or.inr (Or.inl (ia hx))) (fun hx => Or.inr (Or.inr (ib hx)))

private theorem singleton_clade {X : Taxa} {H : Hierarchy} (h : Models X H)
    {x : ℕ} (hx : x ∈ X) : {x} ∈ H := by
  obtain ⟨t,_,rfl,rfl⟩ := h
  exact t.singleton_clade hx

private theorem restrict_singleton {H : Hierarchy} {x : ℕ} (hx : {x} ∈ H) :
    restrictCl H {x} = {{x}} := by
  ext A
  rw [mem_restrictCl, mem_singleton]
  constructor
  · rintro ⟨hna,B,_,rfl⟩
    obtain ⟨y,hy⟩ := hna
    obtain rfl := mem_singleton.mp (mem_inter.mp hy).2
    exact inter_eq_right.mpr (singleton_subset_iff.mpr (mem_inter.mp hy).1)
  · rintro rfl
    exact ⟨singleton_nonempty _, {x}, hx, inter_self _⟩

private theorem pendant_equiv (D : Taxa) (x y : ℕ) :
    (∀ E ∈ singletonCuts D, x ∈ E ↔ y ∈ E) ↔ x = y ∨ (x ∉ D ∧ y ∉ D) := by
  constructor
  · intro h
    by_cases he : x = y
    · exact Or.inl he
    · refine Or.inr ⟨?_,?_⟩
      · intro hx
        have hm := (h {x} (mem_image_of_mem _ hx)).mp (mem_singleton_self x)
        exact he (mem_singleton.mp hm).symm
      · intro hy
        have hm := (h {y} (mem_image_of_mem _ hy)).mpr (mem_singleton_self y)
        exact he (mem_singleton.mp hm)
  · rintro (rfl | ⟨hx,hy⟩) E hE
    · exact Iff.rfl
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hE
      have hneX : x ≠ z := fun he => hx (he ▸ hz)
      have hneY : y ≠ z := fun he => hy (he ▸ hz)
      simp [hneX,hneY]

private theorem piece_at_matched {X C D : Taxa} (hc : C ⊆ X)
    {x : ℕ} (hx : x ∈ X) :
    pieceAt X (insert C (singletonCuts D)) x =
      if x ∈ D then {x} else if x ∈ C then C \ D else (X \ C) \ D := by
  ext y
  have hpred :
      (∀ E ∈ insert C (singletonCuts D), x ∈ E ↔ y ∈ E) ↔
        (x ∈ C ↔ y ∈ C) ∧ (x = y ∨ (x ∉ D ∧ y ∉ D)) := by
    rw [forall_mem_insert, pendant_equiv]
  rw [pieceAt, mem_filter, hpred]
  by_cases hxd : x ∈ D
  · simp only [hxd, not_true_eq_false, false_and, or_false, ite_true, mem_singleton]
    exact ⟨fun h => h.2.2.symm, fun h => by subst y; exact ⟨hx,Iff.rfl,rfl⟩⟩
  · by_cases hxc : x ∈ C
    · simp only [hxd, hxc, ite_false, ite_true, not_false_eq_true, true_iff, true_and, mem_sdiff]
      constructor
      · rintro ⟨_,hy,rfl | hny⟩
        · exact ⟨hxc,hxd⟩
        · exact ⟨hy,hny⟩
      · exact fun ⟨hy,hny⟩ => ⟨hc hy,hy,Or.inr hny⟩
    · simp only [hxd, hxc, ite_false, not_false_eq_true, false_iff, true_and, mem_sdiff]
      constructor
      · rintro ⟨hy,hny,rfl | hnot⟩
        · exact ⟨⟨hx,hxc⟩,hxd⟩
        · exact ⟨⟨hy,hny⟩,hnot⟩
      · exact fun ⟨⟨hy,hny⟩,hnot⟩ => ⟨hy,hny,Or.inr hnot⟩

/-- Once the two residual backbones agree, the single matched cut and
the chosen pendant cuts form an acyclic agreement forest. -/
theorem matched_graft_of_backbones (X C D : Taxa) (H J : Hierarchy)
    (h : Models X H) (j : Models X J) (hcH : C ∈ H) (hcJ : C ∈ J)
    (hcX : C ⊂ X) (hd : D ⊆ X)
    (hi : (C \ D).Nonempty) (ho : ((X \ C) \ D).Nonempty)
    (agreeI : restrictCl H (C \ D) = restrictCl J (C \ D))
    (agreeO : restrictCl H ((X \ C) \ D) = restrictCl J ((X \ C) \ D)) :
    let E := insert C (singletonCuts D)
    agreement X H J E E ∧ acyclic H J (forest X E) := by
  let I := C \ D
  let O := (X \ C) \ D
  let E := insert C (singletonCuts D)
  have hCases (A : Taxa) (ha : A ∈ forest X E) : (∃ x ∈ D, A = {x}) ∨ A = I ∨ A = O := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    change pieceAt X (insert C (singletonCuts D)) x ∈ _ at ha
    rw [piece_at_matched (le_of_lt hcX) hx]
    by_cases hxd : x ∈ D
    · simp only [hxd, ite_true]
      exact Or.inl ⟨x,hxd,rfl⟩
    · simp only [hxd, ite_false]
      by_cases hxc : x ∈ C
      · exact Or.inr (Or.inl (ite_eq_left hxc))
      · exact Or.inr (Or.inr (ite_eq_right hxc))
  have hCut (K : Hierarchy) (hk : Models X K) (hC : C ∈ K) : E ⊆ K.erase X := by
    intro A ha
    rcases mem_insert.mp ha with hAC | ha
    · exact mem_erase.mpr ⟨hAC.trans_ne (ne_of_lt hcX),hAC ▸ hC⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy⟩ := hi
      have hyX := le_of_lt hcX (mem_sdiff.mp hy).1
      have hne : ({x} : Taxa) ≠ X := by
        intro he
        rw [← he] at hyX
        exact (mem_sdiff.mp hy).2 (mem_singleton.mp hyX ▸ hx)
      exact mem_erase.mpr ⟨hne,singleton_clade hk (hd hx)⟩
  refine ⟨⟨hCut H h hcH,hCut J j hcJ,rfl,?_⟩,?_⟩
  · intro A ha
    rcases hCases A ha with ⟨x,hx,rfl⟩ | rfl | rfl
    · rw [restrict_singleton (singleton_clade h (hd hx)),restrict_singleton (singleton_clade j (hd hx))]
    · exact agreeI
    · exact agreeO
  · have hIO : I ≠ O := by
      intro he
      obtain ⟨x,hx⟩ := ho
      have hx' : x ∈ I := he ▸ hx
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
    have hSingleton {x : ℕ} (hx : x ∈ D) : ({x} : Taxa) ≠ I ∧ ({x} : Taxa) ≠ O := by
      constructor
      · intro he
        have hm : x ∈ I := he ▸ mem_singleton_self _
        exact (mem_sdiff.mp hm).2 hx
      · intro he
        have hm : x ∈ O := he ▸ mem_singleton_self _
        exact (mem_sdiff.mp hm).2 hx
    let rank : Taxa → ℕ := fun A => if A = O then 0 else if A = I then 1 else 2
    have hStep (K : Hierarchy) (hk : Models X K) (hC : C ∈ K)
        (A B : Taxa) (ha : A ∈ forest X E) (hb : B ∈ forest X E)
        (hab : above K A B) : rank A < rank B := by
      have hne : A ≠ B := by
        rintro rfl
        obtain ⟨_,_,hB,hNo⟩ := hab.2
        exact hNo hB
      rcases hCases A ha with ⟨x,hx,rfl⟩ | rfl | rfl
      · have hBx := hab.1 {x} (singleton_clade hk (hd hx)) Subset.rfl
        have hnB : B.Nonempty := by
          rcases hCases B hb with ⟨_,_,rfl⟩ | rfl | rfl
          · exact singleton_nonempty _
          · exact hi
          · exact ho
        obtain ⟨z,hz⟩ := hnB
        obtain rfl := mem_singleton.mp (hBx hz)
        exact False.elim (hne (Subset.antisymm (singleton_subset_iff.mpr hz) hBx))
      · rcases hCases B hb with ⟨x,hx,rfl⟩ | rfl | rfl
        · simp [rank,hIO,(hSingleton hx).1,(hSingleton hx).2]
        · exact False.elim (hne rfl)
        · obtain ⟨x,hx⟩ := ho
          have hxC := hab.1 C hC sdiff_subset hx
          exact False.elim ((mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxC)
      · rcases hCases B hb with ⟨x,hx,rfl⟩ | rfl | rfl
        · simp [rank,(hSingleton hx).1,(hSingleton hx).2]
        · simp [rank,hIO]
        · exact False.elim (hne rfl)
    exact ⟨rank, fun A ha B hb hab => hab.elim (hStep H h hcH A B ha hb) (hStep J j hcJ A B ha hb)⟩

end PendantClustering
