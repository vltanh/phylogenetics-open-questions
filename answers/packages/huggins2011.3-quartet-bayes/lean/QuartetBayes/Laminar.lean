module
public import QuartetBayes.Defs
import all QuartetBayes.Defs
@[expose] public section

namespace QuartetBayes

def Laminar {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

theorem laminar_mono {α : Type*} [DecidableEq α] {A B : Finset (Finset α)}
    (hSub : A ⊆ B) (hB : Laminar B) : Laminar A :=
  fun x hx y hy => hB x (hSub hx) y (hSub hy)

theorem laminar_card_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (S : Finset (Finset α)) (hSub : ∀ B ∈ S, B ⊆ U ∧ 2 ≤ B.card)
    (hLam : Laminar S) : S.card ≤ U.card - 1 := by
  classical
  induction size : U.card using Nat.strong_induction_on generalizing U S with
  | ind m ih =>
    let proper := S.erase U
    have hTop : S.card ≤ proper.card + 1 := by
      by_cases h : U ∈ S
      · exact (Finset.card_erase_add_one h).symm.le
      · simp [proper, Finset.erase_eq_of_notMem h]
    by_cases he : proper.Nonempty
    · obtain ⟨B, hB, maximal⟩ := Finset.exists_max_image proper Finset.card he
      have hBU := (hSub B (Finset.mem_erase.mp hB).2).1
      have hBSize := (hSub B (Finset.mem_erase.mp hB).2).2
      have strict : B.card < U.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hBU,(Finset.mem_erase.mp hB).1⟩)
      let inside := proper.filter (fun C => C ⊆ B)
      let outside := proper.filter (fun C => ¬ C ⊆ B)
      have hi : inside ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
      have ho : outside ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
      have hInside (C) (hC : C ∈ inside) : C ⊆ B ∧ 2 ≤ C.card :=
        ⟨(Finset.mem_filter.mp hC).2, (hSub C (hi hC)).2⟩
      have hOutside (C) (hC : C ∈ outside) : C ⊆ U \ B ∧ 2 ≤ C.card := by
        obtain ⟨hProper,hNot⟩ := Finset.mem_filter.mp hC
        obtain ⟨hCU,hCSize⟩ := hSub C (ho hC)
        have hDisjoint : Disjoint C B := by
          rcases hLam C (ho hC) B (Finset.mem_erase.mp hB).2 with h | h | h
          · exact (hNot h).elim
          · have same : B = C := Finset.eq_of_subset_of_card_le h (maximal C hProper)
            exact (hNot same.ge).elim
          · exact h
        exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hCU hx,Finset.disjoint_left.mp hDisjoint hx⟩,hCSize⟩
      have hI := ih B.card (by omega) B inside hInside (laminar_mono hi hLam) rfl
      have hComp : (U \ B).card = U.card - B.card := Finset.card_sdiff_of_subset hBU
      have hO := ih (U \ B).card (by omega) (U \ B) outside hOutside (laminar_mono ho hLam) rfl
      have hPartition : inside ∪ outside = proper := by
        ext C
        simp only [inside,outside,Finset.mem_union,Finset.mem_filter]
        tauto
      have hSep : Disjoint inside outside := by
        exact Finset.disjoint_left.mpr fun _ hx hy =>
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
      have hCard := Finset.card_union_of_disjoint hSep
      rw [hPartition] at hCard
      omega
    · have hEmpty : proper = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      by_cases hn : S.Nonempty
      · obtain ⟨B,hB⟩ := hn
        have hSize := (hSub B hB).2
        have hUB := Finset.card_le_card (hSub B hB).1
        simp only [hEmpty, Finset.card_empty] at hTop
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem proper_laminar_card_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (S : Finset (Finset α)) (hU : 2 ≤ U.card)
    (hSub : ∀ B ∈ S, B ⊂ U ∧ 2 ≤ B.card) (hLam : Laminar S) :
    S.card ≤ U.card - 2 := by
  have hTop : U ∉ S := by
    intro h
    exact (Finset.ssubset_iff_subset_ne.mp (hSub U h).1).2 rfl
  have hBig : Laminar (insert U S) := by
    intro a ha b hb
    have ha' : a = U ∨ a ∈ S := Finset.mem_insert.mp ha
    have hb' : b = U ∨ b ∈ S := Finset.mem_insert.mp hb
    rcases ha' with rfl | ha'
    · rcases hb' with rfl | hb'
      · exact Or.inl (fun _ hx => hx)
      · exact Or.inr (Or.inl (hSub b hb').1.le)
    · rcases hb' with rfl | hb'
      · exact Or.inl (hSub a ha').1.le
      · exact hLam a ha' b hb'
  have h := laminar_card_bound U (insert U S) (fun B hB => by
    rcases Finset.mem_insert.mp hB with rfl | hb
    · exact ⟨fun _ hx => hx, hU⟩
    · exact ⟨(hSub B hb).1.le,(hSub B hb).2⟩) hBig
  rw [Finset.card_insert_of_notMem hTop] at h
  omega

def compatibleClade {α : Type*} [DecidableEq α] (B : Finset α)
    (H : Finset (Finset α)) : Prop :=
  ∀ C ∈ H, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C

theorem binary_maximal {n : ℕ} {a : Fin n} {S : Sides n} (hn : 4 ≤ n)
    (hS : Binary a S) (B : Finset (Fin n)) (hB : a ∉ B ∧ 2 ≤ B.card ∧ B.card + 2 ≤ n)
    (hCompat : compatibleClade B S) : B ∈ S := by
  classical
  let U := (Finset.univ : Finset (Fin n)).erase a
  have hu : U.card = n - 1 := by simp [U, Finset.card_erase_of_mem]
  have hGround (D : Finset (Fin n)) (hD : a ∉ D ∧ 2 ≤ D.card ∧ D.card + 2 ≤ n) :
      D ⊂ U ∧ 2 ≤ D.card := by
    have hSub : D ⊆ U := fun v hv =>
      Finset.mem_erase.mpr ⟨fun he => hD.1 (he ▸ hv), Finset.mem_univ _⟩
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hSub,?_⟩, hD.2.1⟩
    intro eq
    have hs := hD.2.2
    rw [eq,hu] at hs
    omega
  by_contra hMissing
  have hLam : Laminar (insert B S) := by
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with h | h
    · subst X
      rcases Finset.mem_insert.mp hY with h | h
      · subst Y
        exact Or.inl fun v hv => hv
      · exact hCompat Y h
    · rcases Finset.mem_insert.mp hY with h' | h'
      · subst Y
        rcases hCompat X h with hs | hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inl hs
        · exact Or.inr (Or.inr hs.symm)
      · exact hS.2.2 X h Y h'
  have hBound := proper_laminar_card_bound U (insert B S) (by omega)
    (fun D hD => by
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hGround _ hB
      · exact hGround D (hS.2.1 D hD)) hLam
  rw [hu, Finset.card_insert_of_notMem hMissing, hS.1] at hBound
  omega

def anchoredHierarchy {n : ℕ} (a : Fin n) (S : Sides n) : Sides n :=
  let U := (Finset.univ : Finset (Fin n)).erase a
  insert U (S ∪ U.image (fun v => {v}))

theorem anchoredHierarchy_cases {n : ℕ} {a : Fin n} {S : Sides n} {C : Finset (Fin n)} :
    C ∈ anchoredHierarchy a S ↔
      C = Finset.univ.erase a ∨ C ∈ S ∨ ∃ x, x ≠ a ∧ C = {x} := by
  simp only [anchoredHierarchy,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · rintro (h | h | ⟨x,hx,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x,hx,rfl⟩)
  · rintro (h | h | ⟨x,hx,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x,hx,rfl⟩)

theorem hierarchy_subset {n : ℕ} {a : Fin n} {S : Sides n} (hS : Binary a S)
    {C : Finset (Fin n)} (hC : C ∈ anchoredHierarchy a S) :
    C ⊆ Finset.univ.erase a := by
  rcases anchoredHierarchy_cases.mp hC with rfl | h | ⟨x,hx,rfl⟩
  · exact fun _ hx => hx
  · exact fun x hx => Finset.mem_erase.mpr
      ⟨fun he => (hS.2.1 C h).1 (he ▸ hx),Finset.mem_univ _⟩
  · intro y hy
    have hs : y = x := Finset.mem_singleton.mp hy
    subst y
    exact Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩

theorem anchoredHierarchy_laminar {n : ℕ} {a : Fin n} {S : Sides n} (hS : Binary a S) :
    Laminar (anchoredHierarchy a S) := by
  intro A hA B hB
  have hAU := hierarchy_subset hS hA
  have hBU := hierarchy_subset hS hB
  rcases anchoredHierarchy_cases.mp hA with rfl | hA | ⟨x,hx,rfl⟩
  · exact Or.inr (Or.inl hBU)
  · rcases anchoredHierarchy_cases.mp hB with rfl | hB | ⟨y,hy,rfl⟩
    · exact Or.inl hAU
    · exact hS.2.2 A hA B hB
    · by_cases hyA : y ∈ A
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hyA))
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hyA))
  · by_cases hxB : x ∈ B
    · exact Or.inl (Finset.singleton_subset_iff.mpr hxB)
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hxB))

theorem displays_partition_of_inter {n : ℕ} (a : Fin n) (S : Sides n) (hS : Binary a S)
    (W : Finset (Fin n)) (hW : W.card = 4) (C : Finset (Fin n)) (hC : C ∈ anchoredHierarchy a S)
    (hTwo : (W ∩ C).card = 2) (hU : 3 ≤ (W ∩ Finset.univ.erase a).card) :
    (W ∩ C).card = 2 ∧ (W \ C).card = 2 ∧
      Displays S ({W ∩ C, W \ C} : Quartet n) := by
  have hFar : (W \ C).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter W C
    omega
  refine ⟨hTwo,hFar,?_⟩
  have hcS : C ∈ S := by
    rcases anchoredHierarchy_cases.mp hC with rfl | h | ⟨x,_,rfl⟩
    · omega
    · exact h
    · have bound := Finset.card_le_card (Finset.inter_subset_right (s₁:=W) (s₂:={x}))
      simp at bound
      omega
  have hDisj : Disjoint (W ∩ C) (W \ C) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  exact ⟨_,_,rfl,hTwo,hFar,hDisj,C,hcS,
    Or.inl ⟨Finset.inter_subset_right,Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy⟩⟩

end QuartetBayes
