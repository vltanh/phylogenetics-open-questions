module
public import BackboneSearch.State

/-! Exact partition of the retained observations when one new label is inserted. -/
@[expose] public section
namespace BackboneSearch

def observations (C A : Finset Nat) : Finset (Finset Nat) :=
  (A.powersetCard 4).filter (fun q => 3 ≤ (q ∩ C).card)

theorem observations_insert (C A : Finset Nat) (sub : C ⊆ A)
    (x : Nat) (hx : x ∉ A) :
    observations C (insert x A) = observations C A ∪ (C.powersetCard 3).image (insert x) := by
  have hxC : x ∉ C := fun h => hx (sub h)
  ext q
  simp only [observations, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨hqsub, hcard⟩, hcount⟩
    by_cases hxq : x ∈ q
    · right
      have herase : (q.erase x).card = 3 := by
        rw [Finset.card_erase_of_mem hxq, hcard]
      have hs : q ∩ C ⊆ q.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨by
          intro heq
          subst y
          exact hxC (Finset.mem_inter.mp hy).2, (Finset.mem_inter.mp hy).1⟩
      have heq : q ∩ C = q.erase x := Finset.eq_of_subset_of_card_le hs (by omega)
      refine ⟨q.erase x, ⟨?_, herase⟩, Finset.insert_erase hxq⟩
      rw [← heq]
      exact Finset.inter_subset_right
    · left
      refine ⟨⟨?_, hcard⟩, hcount⟩
      intro y hy
      rcases Finset.mem_insert.mp (hqsub hy) with heq | hmem
      · subst y
        exact False.elim (hxq hy)
      · exact hmem
  · rintro (⟨⟨hqsub, hcard⟩, hcount⟩ | ⟨s, ⟨hs, hc⟩, rfl⟩)
    · exact ⟨⟨hqsub.trans (Finset.subset_insert x A), hcard⟩, hcount⟩
    · have hxs : x ∉ s := fun h => hxC (hs h)
      refine ⟨⟨Finset.insert_subset_insert x (hs.trans sub), ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hxs, hc]
      · have hi : insert x s ∩ C = s := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          aesop
        rw [hi, hc]

theorem observations_insert_disjoint (C A : Finset Nat) (sub : C ⊆ A)
    (x : Nat) (hx : x ∉ A) :
    Disjoint (observations C A) ((C.powersetCard 3).image (insert x)) := by
  apply Finset.disjoint_left.mpr
  intro q hq hnew
  have hqsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).1
  rcases Finset.mem_image.mp hnew with ⟨s, hs, rfl⟩
  exact hx (hqsub (Finset.mem_insert_self x s))

theorem retained_self (c : Costs) (B : BTree) : retained B B c = internal c B := by
  unfold retained internal
  congr 1
  apply Finset.filter_eq_self.mpr
  intro q hq
  rcases Finset.mem_powersetCard.mp hq with ⟨hs, hc⟩
  rw [Finset.inter_eq_left.mpr hs, hc]
  omega

theorem retained_mono (c : Costs) (A B T : BTree) (sub : anchorSet A ⊆ anchorSet B) :
    retained A T c ≤ retained B T c := by
  unfold retained
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hc⟩
    apply Finset.mem_filter.mpr
    refine ⟨hmem, hc.trans ?_⟩
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hq, ha⟩
    exact Finset.mem_inter.mpr ⟨hq, sub ha⟩
  · intros
    exact Nat.zero_le _

theorem retained_increment (c : Costs) (B T : BTree)
    (origin : List Bool → List Bool) (seen : List Bool → Nat)
    (inv : RegionInv B T origin seen) (x : Nat) (hx : x ∉ anchorSet T)
    (p : List Bool) (hp : p ∈ sites T) :
    retained B (insertAt T p x) c = retained B T c + placementCost c B x (origin p) := by
  rcases inv with ⟨sub, edge, count, core, future⟩
  have old : (∑ q ∈ observations (anchorSet B) (anchorSet T),
      c q (code (insertAt T p x) q)) = retained B T c := by
    apply Finset.sum_congr rfl
    intro q hq
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).1
    have hxq : x ∉ q := fun h => hx (hsub h)
    rw [code_insert_away q T p x hxq hp]
  have hxc : x ∉ anchorSet B := fun h => hx (sub h)
  have new : (∑ q ∈ ((anchorSet B).powersetCard 3).image (insert x),
      c q (code (insertAt T p x) q)) = placementCost c B x (origin p) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro s hs
      have hsB := (Finset.mem_powersetCard.mp hs).1
      rw [(future x hx p hp (insert x s) (Finset.insert_subset_insert x hsB)).code_eq]
    · intro a ha b hb hab
      have hxa : x ∉ a := fun h => hxc ((Finset.mem_powersetCard.mp ha).1 h)
      have hxb : x ∉ b := fun h => hxc ((Finset.mem_powersetCard.mp hb).1 h)
      have h := congrArg (fun q : Finset Nat => q.erase x) hab
      simpa [hxa, hxb] using h
  change (∑ q ∈ observations (anchorSet B) (anchorSet (insertAt T p x)),
    c q (code (insertAt T p x) q)) = _
  rw [anchorSet_insert T p x hp, observations_insert _ _ sub x hx,
    Finset.sum_union (observations_insert_disjoint _ _ sub x hx), old, new]

end BackboneSearch
