module

public import PendantClustering.Certificates
public import PendantClustering.Laminar

@[expose] public section
namespace PendantClustering
open Finset
open scoped Classical BigOperators

private theorem restrictCl_nested_or_disjoint {X Y : Taxa} {H : Hierarchy} (h : Models X H)
    {A B : Taxa} (ha : A ∈ restrictCl H Y) (hb : B ∈ restrictCl H Y) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  obtain ⟨_,K,hK,rfl⟩ := mem_restrictCl.mp ha
  obtain ⟨_,L,hL,rfl⟩ := mem_restrictCl.mp hb
  rcases clades_nested_or_disjoint h hK hL with hk | hl | hd
  · exact Or.inl (fun _ hx => mem_inter.mpr ⟨hk (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
  · exact Or.inr (Or.inl (fun _ hx => mem_inter.mpr ⟨hl (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩))
  · exact Or.inr (Or.inr (hd.mono inter_subset_left inter_subset_left))

private theorem singleton_quotient_unique {X Y : Taxa} {H J : Hierarchy} (h : Models X H)
    {C D : Taxa} {x : ℕ}
    (hc : C ∈ groups (restrictCl H Y) (restrictCl J Y))
    (hd : D ∈ groups (restrictCl H Y) (restrictCl J Y))
    (ha : {x} ∈ atoms (common (restrictCl H Y) (restrictCl J Y)) C)
    (hb : {x} ∈ atoms (common (restrictCl H Y) (restrictCl J Y)) D) : C = D := by
  obtain ⟨hcK,_⟩ := mem_filter.mp hc
  obtain ⟨hdK,_⟩ := mem_filter.mp hd
  obtain ⟨_,hAC,haMax⟩ := mem_filter.mp ha
  obtain ⟨_,hAD,hbMax⟩ := mem_filter.mp hb
  by_contra hn
  rcases restrictCl_nested_or_disjoint h (mem_inter.mp hcK).1 (mem_inter.mp hdK).1 with hcd | hdc | hdis
  · exact hbMax C hcK hAC (Finset.ssubset_iff_subset_ne.mpr ⟨hcd,hn⟩)
  · exact haMax D hdK hAD (Finset.ssubset_iff_subset_ne.mpr ⟨hdc,fun he => hn he.symm⟩)
  · exact disjoint_left.mp hdis (le_of_lt hAC (mem_singleton_self x)) (le_of_lt hAD (mem_singleton_self x))

private theorem totalDeleted_card (X : Taxa) (H J : Hierarchy) (G : Taxa)
    (ell : ℕ) (h : Models X H) (D : Taxa → Taxa) (hf : fits X H J G D ell) :
    (totalDeleted X H J G D).card = G.card +
      ∑ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)), (D C).card := by
  let Y := X \ G
  let A := restrictCl H Y
  let B := restrictCl J Y
  let U := groups A B
  have hOK : ∀ C ∈ U, localOK A B C (D C) ell := hf.2
  have hDisjoint : (↑U : Set Taxa).PairwiseDisjoint D := by
    intro C hc C' hc' hne
    refine disjoint_left.mpr (fun {x} hx hx' => hne ?_)
    exact singleton_quotient_unique h hc hc' ((hOK C hc).2.1 x hx) ((hOK C' hc').2.1 x hx')
  have hOutside : Disjoint G (U.biUnion D) := by
    apply disjoint_left.mpr
    intro x hx hD
    obtain ⟨C,hC,hxD⟩ := mem_biUnion.mp hD
    have hatom := (hOK C hC).2.1 x hxD
    have hxC := (le_of_lt (mem_filter.mp hatom).2.1) (mem_singleton_self x)
    obtain ⟨_,L,_,heq⟩ := mem_restrictCl.mp (mem_inter.mp (mem_filter.mp hC).1).1
    have hxY : x ∈ Y := (mem_inter.mp (heq ▸ hxC : x ∈ L ∩ Y)).2
    exact (mem_sdiff.mp hxY).2 hx
  change (G ∪ U.biUnion D).card = G.card + ∑ C ∈ U, (D C).card
  rw [card_union_of_disjoint hOutside, card_biUnion hDisjoint]

/-- Every pendant leaf belongs to one quotient, so each local minimum can be
selected independently. -/
theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (_j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card := by
  intro D' hf
  rw [totalDeleted_card X H J G ell h D fit,totalDeleted_card X H J G ell h D' hf]
  exact Nat.add_le_add_left (sum_le_sum (fun C hC => minimal C hC (D' C) (hf.2 C hC))) _

end PendantClustering
