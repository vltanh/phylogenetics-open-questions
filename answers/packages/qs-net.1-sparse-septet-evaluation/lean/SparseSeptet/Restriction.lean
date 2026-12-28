module

public import SparseSeptet.BlockDefs
public import SparseSeptet.Seeds

@[expose] public section

namespace SparseSeptet

theorem children_cover {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : α → β) (d : α → γ) (U : Finset α) :
    CoversEight (children c d U) U := by
  intro R hR hc
  by_cases h : U.image c ⊆ R.image c
  · have hw : R ⊆ window d U (R.image d) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hR hx, Finset.mem_image_of_mem d hx⟩
    have he : (window d U (R.image d)).image c = U.image c :=
      Finset.Subset.antisymm (Finset.image_mono c (Finset.filter_subset _ _))
        (h.trans (Finset.image_mono c hw))
    refine ⟨window d U (R.image d), Finset.mem_union_right _ ?_, hw⟩
    apply Finset.mem_image.mpr
    refine ⟨R.image d, Finset.mem_filter.mpr ⟨?_, Finset.card_image_le.trans hc, he⟩, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.image_mono d hR)
  · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h
    refine ⟨U.filter (fun x => c x ≠ j), Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩), ?_⟩
    intro x hx
    exact Finset.mem_filter.mpr ⟨hR hx, fun he => hj' (Finset.mem_image.mpr ⟨x,hx,he⟩)⟩

/-- Deleting a cell from a family of size at most eight leaves fewer than eight. -/
theorem drop_card {α β : Type*} [DecidableEq α] [DecidableEq β] (c : α → β)
    (U : Finset α) (j : β) (hj : j ∈ U.image c) (h : (U.image c).card ≤ 8) :
    ((U.filter fun x => c x ≠ j).image c).card < 8 := by
  have hh : (U.filter fun x => c x ≠ j).image c ⊆ (U.image c).erase j := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx',hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hx'⟩
  have hs := Finset.card_le_card hh
  rw [Finset.card_erase_of_mem hj] at hs
  omega

/-- A refinement child determines the selected cells of its parent. -/
theorem unique_parent {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : α → β) (d : α → γ) (U U' : Finset α) (I J : Finset γ)
    (h : (window d U I).image c = U.image c)
    (h' : (window d U' J).image c = U'.image c)
    (he : window d U I = window d U' J) : U.image c = U'.image c := by
  rw [← h, ← h', he]

private lemma gap_data {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (A B : Finset α) (z : ℚ) :
    z ∈ orientedGaps f A B ↔ ∃ T D x, T ⊆ A ∧ T.card = 3 ∧ D ⊆ B ∧
      D.card = 4 ∧ x ∈ A ∧ x ∉ T ∧ extensionGap f T D x = z := by
  simp only [orientedGaps, Finset.mem_biUnion, Finset.mem_powersetCard,
    Finset.mem_image, Finset.mem_sdiff]
  aesop

private lemma gaps_cover {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (U A B : Finset α) (ha : A ⊆ U) (hb : B ⊆ U)
    (G : Finset (Finset α)) (hg : CoversEight G U) :
    orientedGaps f A B =
      (usable G A B).biUnion (fun V => orientedGaps f (A ∩ V) (B ∩ V)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨T, D, x, ht, h3, hd, h4, hx, hxt, rfl⟩ := (gap_data f A B z).mp hz
    have hi := Finset.insert_subset hx ht
    have hi4 : (insert x T).card = 4 := by rw [Finset.card_insert_of_notMem hxt, h3]
    have hr : (insert x T ∪ D).card ≤ 8 :=
      (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨V, hv, hc⟩ := hg _ (Finset.union_subset (hi.trans ha) (hd.trans hb)) hr
    have htv : insert x T ⊆ A ∩ V :=
      Finset.subset_inter hi (Finset.subset_union_left.trans hc)
    have hdv : D ⊆ B ∩ V := Finset.subset_inter hd (Finset.subset_union_right.trans hc)
    apply Finset.mem_biUnion.mpr
    refine ⟨V, Finset.mem_filter.mpr ⟨hv, hi4.ge.trans (Finset.card_le_card htv),
      h4.ge.trans (Finset.card_le_card hdv)⟩, (gap_data _ _ _ _).mpr ?_⟩
    exact ⟨T, D, x, (Finset.subset_insert _ _).trans htv, h3, hdv, h4,
      htv (Finset.mem_insert_self _ _), hxt, rfl⟩
  · intro hz
    obtain ⟨V, _, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨T,D,x,ht,h3,hd,h4,hx,hxt,rfl⟩ := (gap_data _ _ _ _).mp h
    exact (gap_data _ _ _ _).mpr ⟨T,D,x,ht.trans Finset.inter_subset_left,h3,
      hd.trans Finset.inter_subset_left,h4,(Finset.mem_inter.mp hx).1,hxt,rfl⟩

theorem restricted_gaps {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (U A B : Finset α) (ha : A ⊆ U) (hb : B ⊆ U)
    (G : Finset (Finset α)) (hg : CoversEight G U) :
    fullGaps f A B =
      (usable G A B).biUnion (fun V => fullGaps f (A ∩ V) (B ∩ V)) := by
  have he : usable G B A = usable G A B := by
    ext V
    simp only [usable, Finset.mem_filter]
    tauto
  have h1 := gaps_cover f U A B ha hb G hg
  have h2 := gaps_cover f U B A hb ha G hg
  rw [he] at h2
  rw [fullGaps, h1, h2]
  exact Finset.biUnion_union.symm


private lemma has_gap {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) :
    (fullGaps f A B).Nonempty := by
  obtain ⟨T,ht,h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ A.card by omega)
  obtain ⟨D,hd,h4⟩ := Finset.exists_subset_card_eq hb
  have hn : (A \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset ht]
    omega
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ha',hx'⟩ := Finset.mem_sdiff.mp hx
  exact ⟨_, gap_mem_full f A B T D x ht h3 hd h4 ha' hx'⟩

private lemma flatten_min {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → Finset ℚ) (hn : (S.biUnion F).Nonempty)
    (hf : ∀ i ∈ S, (F i).Nonempty) :
    finiteMin (S.image (fun i => finiteMin (F i))) = finiteMin (S.biUnion F) := by
  obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp (finite_min_mem _ hn)
  apply le_antisymm
  · exact (finite_min_le _ _ (Finset.mem_image_of_mem _ hi)).trans
      (finite_min_le _ _ hv)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
      (finite_min_mem (S.image (fun i => finiteMin (F i))) (Finset.Nonempty.image (⟨i,hi⟩ : S.Nonempty) _))
    apply finite_min_le
    rw [← he]
    exact Finset.mem_biUnion.mpr ⟨j,hj,finite_min_mem _ (hf _ hj)⟩

theorem combine_exact {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (U A B : Finset α) (ha : A ⊆ U) (hb : B ⊆ U) (ha4 : 4 ≤ A.card) (hb4 : 4 ≤ B.card)
    (G : Finset (Finset α)) (hg : CoversEight G U)
    (table : Finset α → Finset α → Finset α → ℚ)
    (ht : ∀ V ∈ usable G A B, table V (A ∩ V) (B ∩ V) =
      balancedWeight f (A ∩ V) (B ∩ V)) :
    combine G A B table = balancedWeight f A B := by
  have he := restricted_gaps f U A B ha hb G hg
  have hn := has_gap f A B ha4 hb4
  rw [he] at hn
  unfold combine
  have hi : (usable G A B).image (fun V => table V (A ∩ V) (B ∩ V)) =
      (usable G A B).image (fun V => balancedWeight f (A ∩ V) (B ∩ V)) :=
    Finset.image_congr ht
  rw [hi, balancedWeight, he]
  refine flatten_min _ _ hn ?_
  intro V hv
  obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
  exact has_gap _ _ _ hv1 hv2

theorem nonnegative_gaps {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) :
    0 ≤ balancedWeight f A B := by
  have h := finite_min_mem _ (has_gap f A B ha hb)
  have h' (C D : Finset α) (v : ℚ) (hv : v ∈ orientedGaps f C D) : 0 ≤ v := by
    obtain ⟨T,R,x,_,_,_,h4,_,_,rfl⟩ := (gap_data _ _ _ _).mp hv
    exact extension_gap_nonnegative f T R x h4
  exact (Finset.mem_union.mp h).elim (h' A B _) (h' B A _)

theorem local_query {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U H A : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5)
    (ha : A ⊆ U) (hr : r ∈ A) (ha4 : 4 ≤ A.card) (hb4 : 4 ≤ (U \ A).card)
    (G : Finset (Finset α)) (hg : CoversEight G U)
    (table : Finset α → Finset α → Finset α → ℚ)
    (ht : ∀ V ∈ usable G A (U \ A), table V (A ∩ V) ((U \ A) ∩ V) =
      balancedWeight f (A ∩ V) ((U \ A) ∩ V)) :
    (if A ∈ seedOutput f U H r then combine G A (U \ A) table else 0) =
      balancedWeight f A (U \ A) := by
  split
  · exact combine_exact f U A (U \ A) ha Finset.sdiff_subset ha4 hb4 G hg table ht
  · rename_i hn
    apply le_antisymm (nonnegative_gaps f _ _ ha4 hb4)
    by_contra! hp
    exact hn (seed_coverage f hf U H r hh h5
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,hr,ha4,hb4,hp⟩))

end SparseSeptet
