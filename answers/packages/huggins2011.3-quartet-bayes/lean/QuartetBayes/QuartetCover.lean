module
public import QuartetBayes.Laminar
import all QuartetBayes.Defs
@[expose] public section

namespace QuartetBayes

private theorem part_card_at_least_three {n : ℕ} (a : Fin n) (W : Finset (Fin n))
    (hW : W.card = 4) : 3 ≤ (W ∩ Finset.univ.erase a).card := by
  classical
  have hEq : W ∩ Finset.univ.erase a = W.erase a := by
    ext x
    simp [and_comm]
  rw [hEq]
  by_cases ha : a ∈ W
  · rw [Finset.card_erase_of_mem ha,hW]
  · rw [Finset.erase_eq_of_notMem ha,hW]
    decide

private theorem maximal_child {n : ℕ} {a : Fin n} {S : Sides n} (hS : Binary a S)
    (C : Finset (Fin n)) (hC : C ∈ anchoredHierarchy a S) (hSize : 2 ≤ C.card)
    (u : Fin n) (hu : u ∈ C) :
    ∃ M ∈ anchoredHierarchy a S, M ⊂ C ∧ u ∈ M ∧
      ∀ D ∈ anchoredHierarchy a S, D ⊂ C → M ⊆ D → M = D := by
  classical
  let H := anchoredHierarchy a S
  have hNe : u ≠ a := (Finset.mem_erase.mp (hierarchy_subset hS hC hu)).1
  let feasible := H.filter (fun D => D ⊂ C ∧ u ∈ D)
  have hOne : {u} ∈ H := anchoredHierarchy_cases.mpr (Or.inr (Or.inr ⟨u,hNe,rfl⟩))
  have hStrict : ({u} : Finset (Fin n)) ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hu,?_⟩
    intro h
    rw [← h,Finset.card_singleton] at hSize
    omega
  have hExists : feasible.Nonempty := ⟨{u}, Finset.mem_filter.mpr
    ⟨hOne,hStrict,Finset.mem_singleton_self _⟩⟩
  obtain ⟨M,hM,hMax⟩ := Finset.exists_max_image feasible Finset.card hExists
  obtain ⟨hMH,hMC,huM⟩ := Finset.mem_filter.mp hM
  refine ⟨M,hMH,hMC,huM,?_⟩
  intro D hD hDC hMD
  exact Finset.eq_of_subset_of_card_le hMD (hMax D (Finset.mem_filter.mpr ⟨hD,hDC,hMD huM⟩))

private theorem clade_union_compatible {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (hLam : Laminar H)
    {C A B : Finset α}
    (hC : C ∈ H) (hA : A ∈ H) (hB : B ∈ H)
    (hAC : A ⊂ C) (hBC : B ⊂ C)
    (maxA : ∀ D ∈ H, D ⊂ C → A ⊆ D → A = D)
    (maxB : ∀ D ∈ H, D ⊂ C → B ⊆ D → B = D) :
    compatibleClade (A ∪ B) H := by
  intro D hD
  by_cases hCD : C ⊆ D
  · exact Or.inl (Finset.union_subset (hAC.le.trans hCD) (hBC.le.trans hCD))
  have hDC_or : D ⊂ C ∨ Disjoint D C := by
    rcases hLam D hD C hC with h | h | h
    · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => hCD e.ge⟩)
    · exact (hCD h).elim
    · exact Or.inr h
  rcases hDC_or with hDC | hDisj
  · have hAgainst (E : Finset α) (hE : E ∈ H)
        (hMax : ∀ F ∈ H, F ⊂ C → E ⊆ F → E = F) : D ⊆ E ∨ Disjoint D E := by
      rcases hLam D hD E hE with h | h | h
      · exact Or.inl h
      · exact Or.inl (hMax D hD hDC h).ge
      · exact Or.inr h
    rcases hAgainst A hA maxA with h | h
    · exact Or.inr (Or.inl (h.trans Finset.subset_union_left))
    rcases hAgainst B hB maxB with hb | hb
    · exact Or.inr (Or.inl (hb.trans Finset.subset_union_right))
    · exact Or.inr (Or.inr (Finset.disjoint_union_right.mpr ⟨h,hb⟩).symm)
  · exact Or.inr (Or.inr (hDisj.mono_right (Finset.union_subset hAC.le hBC.le)).symm)

theorem covering_quartet {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n) (hS : Binary a S)
    (W : Finset (Fin n)) (hW : W.card = 4) :
    ∃ C ∈ S, (W ∩ C).card = 2 := by
  classical
  let H := anchoredHierarchy a S
  have hLam := anchoredHierarchy_laminar hS
  have hBase := part_card_at_least_three a W hW
  by_contra! impossible
  have notTwo (C) (hC : C ∈ H) : (W ∩ C).card ≠ 2 := by
    rcases anchoredHierarchy_cases.mp hC with rfl | h | ⟨x,_,rfl⟩
    · omega
    · exact impossible C h
    · have bound := Finset.card_le_card (Finset.inter_subset_right (s₁ := W) (s₂ := {x}))
      simp at bound
      omega
  let candidates := H.filter (fun C => 3 ≤ (W ∩ C).card)
  have hnC : candidates.Nonempty := by
    refine ⟨Finset.univ.erase a, Finset.mem_filter.mpr ⟨?_,hBase⟩⟩
    exact anchoredHierarchy_cases.mpr (Or.inl rfl)
  obtain ⟨C,hC,hLeast⟩ := Finset.exists_min_image candidates Finset.card hnC
  obtain ⟨hCH,hThree⟩ := Finset.mem_filter.mp hC
  have hChild (D) (hD : D ∈ H) (hDC : D ⊂ C) : (W ∩ D).card ≤ 1 := by
    have hLT := Finset.card_lt_card hDC
    by_contra! hGe
    have hNZ := notTwo D hD
    have fits : D ∈ candidates := Finset.mem_filter.mpr ⟨hD,by omega⟩
    exact (not_le_of_gt hLT) (hLeast D fits)
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < (W ∩ C).card)
  obtain ⟨A,hAH,hAC,hxA,hMaxA⟩ := maximal_child hS C hCH
    (le_trans (by omega : 2 ≤ (W ∩ C).card) (Finset.card_le_card Finset.inter_subset_right))
    x (Finset.mem_inter.mp hx).2
  obtain ⟨B,hBH,hBC,hyB,hMaxB⟩ := maximal_child hS C hCH
    (le_trans (by omega : 2 ≤ (W ∩ C).card) (Finset.card_le_card Finset.inter_subset_right))
    y (Finset.mem_inter.mp hy).2
  have onlyX (u) (hu : u ∈ W) (huA : u ∈ A) : u = x :=
    Finset.card_le_one.mp (hChild A hAH hAC) u (Finset.mem_inter.mpr ⟨hu,huA⟩)
      x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hxA⟩)
  have onlyY (u) (hu : u ∈ W) (huB : u ∈ B) : u = y :=
    Finset.card_le_one.mp (hChild B hBH hBC) u (Finset.mem_inter.mpr ⟨hu,huB⟩)
      y (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,hyB⟩)
  have hzOut : z ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hxz (onlyX z (Finset.mem_inter.mp hz).1 h).symm
    · exact hyz (onlyY z (Finset.mem_inter.mp hz).1 h).symm
  have hInC : A ∪ B ⊆ C := Finset.union_subset hAC.le hBC.le
  have hProper : A ∪ B ⊂ C :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hInC, fun eq => hzOut (eq ▸ (Finset.mem_inter.mp hz).2)⟩
  have hUnionCard : 2 ≤ (A ∪ B).card := Nat.succ_le_of_lt <| Finset.one_lt_card.mpr
    ⟨x,Finset.mem_union_left _ hxA,y,Finset.mem_union_right _ hyB,hxy⟩
  have hNoAnchor : a ∉ A ∪ B := fun ha =>
    (Finset.mem_erase.mp (hierarchy_subset hS hCH (hInC ha))).1 rfl
  have hBound : (A ∪ B).card + 2 ≤ n := by
    have hlt := Finset.card_lt_card hProper
    have hUC := Finset.card_le_card (hierarchy_subset hS hCH)
    simp [Finset.card_erase_of_mem] at hUC
    omega
  have hCompatH := clade_union_compatible H hLam hCH hAH hBH hAC hBC hMaxA hMaxB
  have hCompat : compatibleClade (A ∪ B) S := fun D hD =>
    hCompatH D (anchoredHierarchy_cases.mpr (Or.inr (Or.inl hD)))
  have hMem := binary_maximal hn hS (A ∪ B) ⟨hNoAnchor,hUnionCard,hBound⟩ hCompat
  have equality : A = A ∪ B := hMaxA (A ∪ B)
    (anchoredHierarchy_cases.mpr (Or.inr (Or.inl hMem))) hProper Finset.subset_union_left
  exact hxy (onlyX y (Finset.mem_inter.mp hy).1 (equality ▸ Finset.mem_union_right A hyB)).symm

def quartetSupport {n : ℕ} (q : Quartet n) : Finset (Fin n) := q.biUnion id

private theorem support_pair {n : ℕ} (A B : Finset (Fin n)) :
    quartetSupport ({A,B} : Quartet n) = A ∪ B := by
  classical
  ext x
  simp only [quartetSupport,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton,
    id_eq,Finset.mem_union]
  constructor
  · rintro ⟨C, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨A,Or.inl rfl,h⟩
    · exact ⟨B,Or.inr rfl,h⟩

private theorem near_far_partition {n : ℕ} (N F C : Finset (Fin n))
    (hNear : N ⊆ C) (hFar : Disjoint F C) :
    (N ∪ F) ∩ C = N ∧ (N ∪ F) \ C = F := by
  refine ⟨?_,?_⟩ <;> ext x
  · constructor
    · intro hx
      obtain ⟨hNF,hxC⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hNF with hN | hF
      · exact hN
      · exact ((Finset.disjoint_left.mp hFar hF) hxC).elim
    · exact fun hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left F hx, hNear hx⟩
  · constructor
    · intro hx
      obtain ⟨hNF,hxC⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp hNF with hN | hF
      · exact (hxC (hNear hN)).elim
      · exact hF
    · exact fun hx => Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right N hx, Finset.disjoint_left.mp hFar hx⟩

theorem displayed_support {n : ℕ} (S : Sides n) (q : Quartet n) (h : Displays S q) :
    (quartetSupport q).card = 4 ∧
      ∃ C ∈ S, (quartetSupport q ∩ C).card = 2 ∧ (quartetSupport q \ C).card = 2 ∧
        q = {quartetSupport q ∩ C, quartetSupport q \ C} := by
  obtain ⟨A,B,rfl,hA,hB,hAB,C,hC,h⟩ := h
  rw [support_pair]
  refine ⟨by rw [Finset.card_union_of_disjoint hAB,hA,hB], C,hC,?_⟩
  rcases h with ⟨hNear,hFar⟩ | ⟨hNear,hFar⟩
  · obtain ⟨h1,h2⟩ := near_far_partition A B C hNear hFar
    rw [h1,h2,hA,hB]
    simp
  · rw [Finset.union_comm A B]
    obtain ⟨h1,h2⟩ := near_far_partition B A C hNear hFar
    rw [h1,h2,hA,hB]
    simp only [Finset.pair_comm A B, true_and]

private theorem same_far_of_same_near {α : Type*} [DecidableEq α] (W C D : Finset α)
    (h : W ∩ C = W ∩ D) : W \ C = W \ D := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · intro ⟨hx,hn⟩
    refine ⟨hx,fun hd => hn ?_⟩
    exact (Finset.mem_inter.mp (h.symm ▸ Finset.mem_inter.mpr ⟨hx,hd⟩)).2
  · intro ⟨hx,hn⟩
    refine ⟨hx,fun hc => hn ?_⟩
    exact (Finset.mem_inter.mp (h ▸ Finset.mem_inter.mpr ⟨hx,hc⟩)).2

private theorem laminar_splits_unique {α : Type*} [DecidableEq α] (W C D : Finset α)
    (hLam : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    (hCn : (W ∩ C).card = 2) (hDn : (W ∩ D).card = 2)
    (hCf : (W \ C).card = 2) (hDf : (W \ D).card = 2) :
    ({W ∩ C, W \ C} : Finset (Finset α)) = {W ∩ D, W \ D} := by
  rcases hLam with h | h | h
  · have eq : W ∩ C = W ∩ D := Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h (Finset.mem_inter.mp hx).2⟩)
      (hDn.trans hCn.symm).le
    rw [eq,same_far_of_same_near W C D eq]
  · have eq : W ∩ D = W ∩ C := Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h (Finset.mem_inter.mp hx).2⟩)
      (hCn.trans hDn.symm).le
    rw [eq,same_far_of_same_near W D C eq]
  · have eqN : W ∩ C = W \ D := Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hx).1,Finset.disjoint_left.mp h (Finset.mem_inter.mp hx).2⟩)
      (hDf.trans hCn.symm).le
    have eqF : W ∩ D = W \ C := Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hx).1,Finset.disjoint_left.mp h.symm (Finset.mem_inter.mp hx).2⟩)
      (hCf.trans hDn.symm).le
    rw [eqN,← eqF,Finset.pair_comm]

theorem displayed_support_injective {n : ℕ} {S : Sides n} (hLam : Laminar S)
    {q q' : Quartet n} (hq : Displays S q) (hq' : Displays S q')
    (supportEq : quartetSupport q = quartetSupport q') : q = q' := by
  obtain ⟨_,C,hC,hCn,hCf,hShape⟩ := displayed_support S q hq
  obtain ⟨_,D,hD,hDn,hDf,hShape'⟩ := displayed_support S q' hq'
  have h := laminar_splits_unique (quartetSupport q) C D (hLam C hC D hD)
    hCn (supportEq.symm ▸ hDn) hCf (supportEq.symm ▸ hDf)
  exact hShape.trans (h.trans ((supportEq.symm ▸ hShape').symm))

theorem quartetSupport_surjective {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n)
    (hS : Binary a S) (W : Finset (Fin n)) (hW : W.card = 4) :
    ∃ q : Quartet n, Displays S q ∧ quartetSupport q = W := by
  obtain ⟨C,hC,hTwo⟩ := covering_quartet hn a S hS W hW
  have hcH : C ∈ anchoredHierarchy a S := anchoredHierarchy_cases.mpr (Or.inr (Or.inl hC))
  have hDisplay := (displays_partition_of_inter a S hS W hW C hcH hTwo (part_card_at_least_three a W hW)).2.2
  refine ⟨{W ∩ C,W \ C},hDisplay,?_⟩
  rw [support_pair]
  ext x
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

end QuartetBayes
