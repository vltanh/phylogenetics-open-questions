module
public import StrideConsistency.Defs

@[expose] public section
namespace StrideConsistency
variable {α : Type*} [DecidableEq α]

namespace Tree

theorem taxa_nonempty (s : Tree α) : s.taxa.Nonempty := by
  induction s with
  | tip a => exact ⟨a, by simp [taxa]⟩
  | fork l r ihl ihr => exact ihl.mono Finset.subset_union_left

theorem taxa_mem_clades (s : Tree α) : s.taxa ∈ s.clades := by
  cases s <;> simp [taxa, clades]

theorem clade_subset {s : Tree α} {C : Finset α} (hC : C ∈ s.clades) : C ⊆ s.taxa := by
  induction s with
  | tip a =>
      simp only [clades, Finset.mem_singleton] at hC
      subst C
      exact Finset.Subset.refl _
  | fork l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hC | hC
      · exact Finset.Subset.refl _
      · exact (ihl hC).trans Finset.subset_union_left
      · exact (ihr hC).trans Finset.subset_union_right

theorem clade_nonempty {s : Tree α} {C : Finset α} (hC : C ∈ s.clades) : C.Nonempty := by
  induction s with
  | tip a =>
      simp only [clades, Finset.mem_singleton] at hC
      subst C
      exact ⟨a, by simp⟩
  | fork l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hC | hC
      · exact l.taxa_nonempty.mono Finset.subset_union_left
      · exact ihl hC
      · exact ihr hC

theorem blocks_cover (s : Tree α) : BlocksCover s.blocks s.taxa s := by
  constructor
  · simp [blocks]
  · intro C hC
    constructor
    · simp [blocks, hC]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨C, hC, rfl⟩))

end Tree

theorem noLoss_taxa {s g : Tree α} (h : NoLoss s g) : g.taxa = s.taxa := by
  induction h with
  | tip a => rfl
  | speciate h₁ h₂ ih₁ ih₂ => simp [Tree.taxa, ih₁, ih₂]
  | duplicate h₁ h₂ ih₁ ih₂ => simp [Tree.taxa, ih₁, ih₂]

theorem noLoss_refl (s : Tree α) : NoLoss s s := by
  induction s with
  | tip a => exact NoLoss.tip a
  | fork l r hl hr => exact NoLoss.speciate hl hr

theorem minimum_block_exact {blocks : Finset (Finset α)} {X B : Finset α}
    (hX : X ∈ blocks) (h : MinimumBlock blocks X B) : B = X := by
  exact (Finset.eq_of_subset_of_card_le h.2.1
    (h.2.2 X hX (Finset.Subset.refl _))).symm

theorem minimum_block_self {blocks : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ blocks) : MinimumBlock blocks X X := by
  exact ⟨hX, Finset.Subset.refl _, fun C _ h => Finset.card_le_card h⟩

theorem pair_call_exact {blocks : Finset (Finset α)} {U X Y B : Finset α}
    (hX : X ∈ blocks) (hY : Y ∈ blocks) (h : PairCall blocks U X Y B) :
    B = X ∧ B = Y := by
  exact ⟨minimum_block_exact hX h.2.2.2.1,
    minimum_block_exact hY h.2.2.2.2⟩

theorem no_pair_disjoint {blocks : Finset (Finset α)} {U X Y B : Finset α}
    (hX : X ∈ blocks) (hY : Y ∈ blocks) (hd : Disjoint X Y) :
    ¬PairCall blocks U X Y B := by
  intro h
  obtain ⟨bX, bY⟩ := pair_call_exact hX hY h
  obtain ⟨x, hx⟩ := h.1
  have hxy : X = Y := bX.symm.trans bY
  exact Finset.disjoint_left.mp hd hx (hxy ▸ hx)

theorem outside_mem {blocks : Finset (Finset α)} {U C O : Finset α}
    (hU : U ∈ blocks) (hC : U \ C ∈ blocks) (hO : Outside U C O) : O ∈ blocks := by
  rcases hO with rfl | rfl <;> assumption

theorem no_pair_outside {blocks : Finset (Finset α)} {U C O X B : Finset α}
    (hX : X ∈ blocks) (hOmem : O ∈ blocks) (hsub : X ⊆ C)
    (hO : Outside U C O) : ¬PairCall blocks U X O B := by
  intro h
  rcases hO with rfl | rfl
  · apply no_pair_disjoint hX hOmem _ h
    apply Finset.disjoint_left.mpr
    intro x hx hxc
    exact (Finset.mem_sdiff.mp hxc).2 (hsub hx)
  · exact h.2.2.1 (pair_call_exact hX hOmem h).2

theorem outside_duplicate {U C O : Finset α} (hsub : C ⊆ U)
    (hO : Outside U C O) : Outside U C (O ∪ C) := by
  right
  rcases hO with rfl | rfl
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hsub hx
    · intro hx
      by_cases hc : x ∈ C
      · exact Or.inr hc
      · exact Or.inl ⟨hx, hc⟩
  · exact Finset.union_eq_left.mpr hsub

theorem outside_speciate_left {U A B O : Finset α}
    (hsub : A ∪ B ⊆ U) (hd : Disjoint A B)
    (hO : Outside U (A ∪ B) O) : Outside U A (O ∪ B) := by
  rcases hO with rfl | rfl
  · left
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, hn⟩ | hx)
      · exact ⟨hx, fun ha => hn (Or.inl ha)⟩
      · exact ⟨hsub (Finset.mem_union_right _ hx),
          fun ha => Finset.disjoint_left.mp hd ha hx⟩
    · rintro ⟨hx, hna⟩
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hx, fun h => h.elim hna hb⟩
  · right
    exact Finset.union_eq_left.mpr (Finset.subset_union_right.trans hsub)

theorem outside_speciate_right {U A B O : Finset α}
    (hsub : A ∪ B ⊆ U) (hd : Disjoint A B)
    (hO : Outside U (A ∪ B) O) : Outside U B (O ∪ A) := by
  apply outside_speciate_left (A := B) (B := A)
  · simpa [Finset.union_comm] using hsub
  · exact hd.symm
  · simpa [Finset.union_comm] using hO

theorem blocks_cover_left {blocks : Finset (Finset α)} {U : Finset α} {l r : Tree α}
    (h : BlocksCover blocks U (.fork l r)) : BlocksCover blocks U l := by
  refine ⟨h.1, ?_⟩
  intro C hC
  apply h.2 C
  simp [Tree.clades, hC]

theorem blocks_cover_right {blocks : Finset (Finset α)} {U : Finset α} {l r : Tree α}
    (h : BlocksCover blocks U (.fork l r)) : BlocksCover blocks U r := by
  refine ⟨h.1, ?_⟩
  intro C hC
  apply h.2 C
  simp [Tree.clades, hC]

/-- The substantive genealogy-to-certificate induction. -/
theorem noLoss_detected_clade_general {s g : Tree α} (history : NoLoss s g)
    {blocks : Finset (Finset α)} {U O B : Finset α}
    (valid : s.Valid) (sub : s.taxa ⊆ U) (cover : BlocksCover blocks U s)
    (outside : Outside U s.taxa O) (call : Detected blocks U O g B) :
    B ∈ s.clades := by
  induction history generalizing U O B blocks with
  | tip a => cases call
  | @speciate s₁ s₂ g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      have eq₁ := noLoss_taxa h₁
      have eq₂ := noLoss_taxa h₂
      have v₁ := valid.1
      have v₂ := valid.2.1
      have disj := valid.2.2
      have cover₁ := blocks_cover_left cover
      have cover₂ := blocks_cover_right cover
      have mem₁ := (cover₁.2 _ s₁.taxa_mem_clades).1
      have mem₂ := (cover₂.2 _ s₂.taxa_mem_clades).1
      have memO := outside_mem cover.1
        (cover.2 _ (Tree.fork s₁ s₂).taxa_mem_clades).2 outside
      cases call with
      | here localCall =>
          simp only [LocalCall, eq₁, eq₂] at localCall
          rcases localCall with h | h | h
          · exact False.elim (no_pair_disjoint mem₁ mem₂ disj h)
          · exact False.elim (no_pair_outside mem₁ memO
              Finset.subset_union_left outside h)
          · exact False.elim (no_pair_outside mem₂ memO
              Finset.subset_union_right outside h)
      | left down =>
          rw [eq₂] at down
          have got := ih₁ v₁ (Finset.subset_union_left.trans sub) cover₁
            (outside_speciate_left sub disj outside) down
          simp [Tree.clades, got]
      | right down =>
          rw [eq₁] at down
          have got := ih₂ v₂ (Finset.subset_union_right.trans sub) cover₂
            (outside_speciate_right sub disj outside) down
          simp [Tree.clades, got]
  | @duplicate s g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      have eq₁ := noLoss_taxa h₁
      have eq₂ := noLoss_taxa h₂
      have memS := (cover.2 _ s.taxa_mem_clades).1
      have memO := outside_mem cover.1 (cover.2 _ s.taxa_mem_clades).2 outside
      cases call with
      | here localCall =>
          simp only [LocalCall, eq₁, eq₂] at localCall
          rcases localCall with h | h | h
          · rw [(pair_call_exact memS memS h).1]
            exact s.taxa_mem_clades
          · exact False.elim (no_pair_outside memS memO (Finset.Subset.refl _) outside h)
          · exact False.elim (no_pair_outside memS memO (Finset.Subset.refl _) outside h)
      | left down =>
          rw [eq₂] at down
          exact ih₁ valid sub cover (outside_duplicate sub outside) down
      | right down =>
          rw [eq₁] at down
          exact ih₂ valid sub cover (outside_duplicate sub outside) down

theorem noLoss_detected_clade {s g : Tree α} (valid : s.Valid)
    (history : NoLoss s g) {B : Finset α}
    (call : Detected s.blocks s.taxa ∅ g B) : B ∈ s.clades := by
  exact noLoss_detected_clade_general history valid (Finset.Subset.refl _)
    s.blocks_cover (Or.inl (by simp)) call

theorem detected_proper {blocks : Finset (Finset α)} {U O B : Finset α} {g : Tree α}
    (call : Detected blocks U O g B) : B ≠ U := by
  induction call with
  | here h => rcases h with h | h | h <;> exact h.2.2.1
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem noLoss_sound_calls {s g : Tree α} (valid : s.Valid) (history : NoLoss s g)
    (calls : List (Finset α))
    (actual : ∀ C ∈ calls, Detected s.blocks s.taxa ∅ g C) : SoundCalls s calls := by
  intro C hC
  exact ⟨noLoss_detected_clade valid history (actual C hC), detected_proper (actual C hC)⟩

theorem isolated_duplication_call {a b : Tree α}
    (valid : (Tree.fork a b).Valid) :
    Detected (Tree.fork a b).blocks (Tree.fork a b).taxa ∅
      (.fork (.fork a a) b) a.taxa := by
  have proper : a.taxa ≠ a.taxa ∪ b.taxa := by
    intro h
    obtain ⟨x, hx⟩ := b.taxa_nonempty
    have ha : x ∈ a.taxa := by
      rw [h]
      exact Finset.mem_union_right _ hx
    exact Finset.disjoint_left.mp valid.2.2 ha hx
  apply Detected.left
  apply Detected.here
  apply Or.inl
  have memA : a.taxa ∈ (Tree.fork a b).blocks := by
    exact (((Tree.fork a b).blocks_cover).2 a.taxa
      (by simp [Tree.clades, a.taxa_mem_clades])).1
  exact ⟨a.taxa_nonempty, a.taxa_nonempty, proper,
    minimum_block_self memA, minimum_block_self memA⟩

theorem child_taxa_properties (s : Tree α) {C : Finset α}
    (hC : C ∈ s.childTaxa) : C.Nonempty ∧ C ⊆ s.taxa := by
  cases s with
  | tip a =>
      simp only [Tree.childTaxa, List.mem_singleton] at hC
      subst C
      exact ⟨⟨a, by simp⟩, Finset.Subset.refl _⟩
  | fork l r =>
      simp only [Tree.childTaxa, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact ⟨l.taxa_nonempty, Finset.subset_union_left⟩
      · exact ⟨r.taxa_nonempty, Finset.subset_union_right⟩

theorem frontier_properties (s : Tree α) {C : Finset α}
    (hC : C ∈ s.frontier) : C.Nonempty ∧ C ⊆ s.taxa := by
  cases s with
  | tip a =>
      simp only [Tree.frontier, List.mem_singleton] at hC
      subst C
      exact ⟨⟨a, by simp⟩, Finset.Subset.refl _⟩
  | fork l r =>
      simp only [Tree.frontier, List.mem_append] at hC
      rcases hC with hC | hC
      · obtain ⟨hn, hs⟩ := child_taxa_properties l hC
        exact ⟨hn, hs.trans Finset.subset_union_left⟩
      · obtain ⟨hn, hs⟩ := child_taxa_properties r hC
        exact ⟨hn, hs.trans Finset.subset_union_right⟩

theorem exact_copy_hits (s : Tree α) : HitsFrontier s s := by
  intro C hC
  obtain ⟨⟨x, hx⟩, hs⟩ := frontier_properties s hC
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, hs hx⟩⟩

theorem exact_copy_matches (s : Tree α) : FirstSplitMatches s s := by
  cases s with
  | tip a => exact Finset.Subset.refl _
  | fork l r => exact Or.inl ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem isolated_duplication_strong {a b : Tree α}
    (valid : (Tree.fork a b).Valid) (ha : 1 < a.taxa.card) :
    StrongPairCall (Tree.fork a b).blocks (Tree.fork a b).taxa a a a := by
  have memA : a.taxa ∈ (Tree.fork a b).blocks := by
    exact (((Tree.fork a b).blocks_cover).2 a.taxa
      (by simp [Tree.clades, a.taxa_mem_clades])).1
  have proper : a.taxa ≠ (Tree.fork a b).taxa := by
    intro h
    obtain ⟨x, hx⟩ := b.taxa_nonempty
    have hxA : x ∈ a.taxa := by
      rw [h]
      exact Finset.mem_union_right _ hx
    exact Finset.disjoint_left.mp valid.2.2 hxA hx
  exact ⟨ha, ha, ⟨a.taxa_nonempty, a.taxa_nonempty, proper,
    minimum_block_self memA, minimum_block_self memA⟩,
    exact_copy_hits a, exact_copy_hits a, exact_copy_matches a, exact_copy_matches a⟩

end StrideConsistency
