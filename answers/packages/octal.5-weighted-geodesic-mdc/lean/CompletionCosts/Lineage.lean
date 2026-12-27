module
public import CompletionCosts.Basic

@[expose] public noncomputable section
namespace CompletionCosts

theorem lineageCover {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (sub : C ⊆ labels T) :
    ∃ D : Finset (Finset α), D.card = lineageCount T C ∧
      (∀ A ∈ D, A ∈ clusters T ∧ A ⊆ C ∧
        ∀ B ∈ clusters T, A ⊆ B → B ⊆ C → B = A) ∧
      ∀ x ∈ C, ∃ A ∈ D, x ∈ A := by
  classical
  let D := (clusters T).filter fun A => A ⊆ C ∧
    ∀ B ∈ clusters T, A ⊆ B → B ⊆ C → B = A
  refine ⟨D, rfl, fun A ha => Finset.mem_filter.mp ha, ?_⟩
  intro x hx
  let family := (clusters T).filter fun A => x ∈ A ∧ A ⊆ C
  have singleton : {x} ∈ family := Finset.mem_filter.mpr
    ⟨singleton_clade (sub hx), Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hx⟩
  obtain ⟨A, ha, best⟩ := Finset.exists_max_image family Finset.card ⟨_, singleton⟩
  obtain ⟨clade, member, inside⟩ := Finset.mem_filter.mp ha
  refine ⟨A, Finset.mem_filter.mpr ⟨clade, inside, ?_⟩, member⟩
  intro B hb ab bc
  exact (Finset.eq_of_subset_of_card_le ab
    (best B (Finset.mem_filter.mpr ⟨hb, ab member, bc⟩))).symm

theorem lineagePositive {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (sub : C ⊆ labels T) (hne : C.Nonempty) : 0 < lineageCount T C := by
  obtain ⟨D, size, _, cover⟩ := lineageCover T C sub
  obtain ⟨x, hx⟩ := hne
  obtain ⟨A, ha, _⟩ := cover x hx
  rw [← size]
  exact Finset.card_pos.mpr ⟨A, ha⟩

theorem coverBound {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (D : Finset (Finset α)) (nd : (leafList T).Nodup) (sub : C ⊆ labels T)
    (member : ∀ A ∈ D, A ∈ clusters T ∧ A ⊆ C)
    (cover : ∀ x ∈ C, ∃ A ∈ D, x ∈ A) : lineageCount T C ≤ D.card := by
  obtain ⟨F, size, maximal, _⟩ := lineageCover T C sub
  have choose (A : F) : ∃ B : D, (B : Finset α) ⊆ A.val := by
    obtain ⟨clade, inside, top⟩ := maximal A A.property
    obtain ⟨x, hx⟩ := cluster_nonempty clade
    obtain ⟨B, hb, xb⟩ := cover x (inside hx)
    obtain ⟨tree, subB⟩ := member B hb
    refine ⟨⟨B, hb⟩, ?_⟩
    rcases laminar nd clade tree ⟨x, Finset.mem_inter.mpr ⟨hx, xb⟩⟩ with ab | ba
    · exact (top B tree ab subB).le
    · exact ba
  choose f hf using choose
  rw [← size]
  apply Finset.card_le_card_of_injective (f := f)
  intro A B eq
  obtain ⟨ac, ain, atop⟩ := maximal A A.property
  obtain ⟨bc, bin, btop⟩ := maximal B B.property
  obtain ⟨x, hx⟩ := cluster_nonempty (member (f A) (f A).property).1
  have xb : x ∈ (f B).val := eq ▸ hx
  rcases laminar nd ac bc ⟨x, Finset.mem_inter.mpr ⟨hf A hx, hf B xb⟩⟩ with ab | ba
  · exact Subtype.ext (atop B bc ab bin).symm
  · exact Subtype.ext (btop A ac ba ain)

theorem lineageOne {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (nd : (leafList T).Nodup) (sub : C ⊆ labels T) :
    lineageCount T C = 1 ↔ C ∈ clusters T := by
  constructor
  · intro one
    obtain ⟨D, size, member, cover⟩ := lineageCover T C sub
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp (size.trans one)
    obtain ⟨clade, inside, _⟩ := member A (Finset.mem_singleton_self A)
    have same : A = C := by
      apply Finset.Subset.antisymm inside
      intro x hx
      obtain ⟨B, hb, xb⟩ := cover x hx
      exact (Finset.mem_singleton.mp hb) ▸ xb
    exact same ▸ clade
  · intro clade
    have lower := lineagePositive T C sub (cluster_nonempty clade)
    have upper := coverBound T C {C} nd sub
      (by intro A h; rw [Finset.mem_singleton] at h; subst A; exact ⟨clade, Finset.Subset.refl _⟩)
      (fun _ hx => ⟨C, Finset.mem_singleton_self _, hx⟩)
    rw [Finset.card_singleton] at upper
    omega

theorem lineageZero {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (sub : C ⊆ labels T) : lineageCount T C = 0 ↔ C = ∅ := by
  constructor
  · intro h
    exact Finset.not_nonempty_iff_eq_empty.mp fun he => (lineagePositive T C sub he).ne' h
  · intro h
    obtain ⟨D, size, member, _⟩ := lineageCover T C sub
    rw [← size, Finset.card_eq_zero]
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨A, ha⟩
    obtain ⟨clade, inside, _⟩ := member A ha
    exact ((cluster_nonempty clade).mono inside).ne_empty h

theorem restrictionBound {α : Type*} [DecidableEq α] (g G : Tree α)
    (gene : (leafList g).Nodup) (projection : restrictClusters G (labels g) = clusters g)
    (C : Finset α) (sub : C ⊆ labels G) :
    lineageCount g (C ∩ labels g) ≤ lineageCount G C := by
  obtain ⟨D, size, member, cover⟩ := lineageCover G C sub
  let E := (D.image (fun A => A ∩ labels g)).erase ∅
  have fits (B : Finset α) (hb : B ∈ E) : B ∈ clusters g ∧ B ⊆ C ∩ labels g := by
    obtain ⟨ne, image⟩ := Finset.mem_erase.mp hb
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp image
    obtain ⟨clade, inside, _⟩ := member A ha
    rw [← projection]
    exact ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_image.mpr ⟨A, clade, rfl⟩⟩,
      Finset.inter_subset_inter_right inside⟩
  have spans (x : α) (hx : x ∈ C ∩ labels g) : ∃ B ∈ E, x ∈ B := by
    obtain ⟨xc, xg⟩ := Finset.mem_inter.mp hx
    obtain ⟨A, ha, xa⟩ := cover x xc
    have mem := Finset.mem_inter.mpr ⟨xa, xg⟩
    exact ⟨A ∩ labels g, Finset.mem_erase.mpr
      ⟨(show (A ∩ labels g).Nonempty from ⟨x, mem⟩).ne_empty, Finset.mem_image.mpr ⟨A, ha, rfl⟩⟩,
      mem⟩
  rw [← size]
  exact (coverBound g _ E gene Finset.inter_subset_right fits spans).trans
    (Finset.card_erase_le.trans Finset.card_image_le)

theorem lineageLower {α : Type*} [DecidableEq α] (S g G : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (completion : Completes S g G)
    (C : Finset α) (clade : C ∈ clusters S) :
    max 1 (lineageCount g (C ∩ labels g)) ≤ lineageCount G C := by
  have sub : C ⊆ labels G := by rw [completion.2.1]; exact label_subset clade
  have one := (lineageOne S C species (label_subset clade)).mpr clade
  have positive : 0 < lineageCount G C := by
    apply Nat.pos_of_ne_zero
    rw [ne_eq, lineageZero G C sub, ← lineageZero S C (label_subset clade), one]
    decide
  apply max_le positive
  by_cases root : C = labels S
  · rw [root, Finset.inter_eq_right.mpr subset,
      (lineageOne g _ gene (Finset.Subset.refl _)).mpr (root_clade g)]
    exact root ▸ positive
  · exact restrictionBound g G gene completion.2.2 C sub

end CompletionCosts
