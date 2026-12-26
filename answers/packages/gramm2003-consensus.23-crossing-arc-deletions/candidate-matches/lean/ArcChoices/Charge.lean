module
public import ArcChoices.Packing
@[expose] public noncomputable section
namespace ArcChoices
open scoped Classical
open Finset
variable {n m : ℕ} {A : Word n} {B : Word m} {p q : Cell n m}

theorem charge_bound (A : Word n) (B : Word m) (V S T D : Finset (Cell n m))
    (f : Cell n m → Fin n ⊕ Fin m) (h : Half A B V S T) (c : Charge V D f) :
    2 * S.card + T.card ≤ n + m + D.card := by
  have left : (S.image Prod.fst).card = S.card := by
    apply card_image_iff.mpr
    intro a ha b hb e
    by_contra ne
    exact (h.2.2.1 _ ha _ hb ne).different.1 e
  have right : (S.image Prod.snd).card = S.card := by
    apply card_image_iff.mpr
    intro a ha b hb e
    by_contra ne
    exact (h.2.2.1 _ ha _ hb ne).different.2 e
  let U := (S.image Prod.fst).disjSum (S.image Prod.snd)
  have sub : T \ D ⊆ V \ D := sdiff_subset_sdiff h.2.1 (Subset.refl D)
  have inject : ((T \ D).image f).card = (T \ D).card :=
    card_image_iff.mpr (c.1.mono sub)
  have sep : Disjoint U ((T \ D).image f) := by
    rw [disjoint_left]
    intro z hz hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    have diff (p) (hp : p ∈ S) := (h.2.2.2 p hp q (mem_sdiff.mp hq).1).different
    rcases c.2 q (sub hq) with e|e
    · rw [e] at hz
      obtain ⟨p,hp,eq⟩ := mem_image.mp (inl_mem_disjSum.mp hz)
      exact (diff _ hp).1 eq
    rw [e] at hz
    obtain ⟨p,hp,eq⟩ := mem_image.mp (inr_mem_disjSum.mp hz)
    exact (diff _ hp).2 eq
  have bound := card_le_univ (U ∪ (T \ D).image f)
  rw [card_union_of_disjoint sep,inject,card_disjSum,left,right,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at bound
  have cover : T ⊆ (T \ D) ∪ D := by
    intro a ha
    by_cases e : a ∈ D
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,e⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  omega

theorem packing_bound (A : Word n) (B : Word m) (V S T : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (h : Half A B V S T) :
    2 * S.card + T.card ≤ 2 * P.card := by
  have count (I : Finset (Cell n m)) (hi : I ⊆ V) :
      I.card = ∑ g ∈ P, (g ∩ I).card := by
    have dis : (↑P : Set _).PairwiseDisjoint (fun g => g ∩ I) := by
      intro g hg k hk ne
      exact (hp.2.2 g hg k hk ne).mono inter_subset_left inter_subset_left
    rw [← card_biUnion dis]
    congr 1
    ext x
    simp only [mem_biUnion,mem_inter]
    constructor
    · intro hx
      have u := hi hx
      rw [← hp.1] at u
      obtain ⟨g,hg,t⟩ := mem_biUnion.mp u
      exact ⟨g,hg,t,hx⟩
    rintro ⟨_,_,_,t⟩
    exact t
  rw [count S h.1,count T h.2.1,mul_sum,← sum_add_distrib]
  rw [show 2 * P.card = ∑ _ ∈ P, (2 : ℕ) by simp [mul_comm]]
  apply sum_le_sum
  intro g hg
  by_cases e : (g ∩ S).Nonempty
  · obtain ⟨p,u⟩ := e
    obtain ⟨pg,ps⟩ := mem_inter.mp u
    have one : (g ∩ S).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨xg,xs⟩ := mem_inter.mp hx
      obtain ⟨yg,ys⟩ := mem_inter.mp hy
      exact by_contra fun ne =>
        (hp.2.1 _ hg).2.2 _ xg _ yg ne (h.2.2.1 _ xs _ ys ne)
    have zero : (g ∩ T).card = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨qg,qt⟩ := mem_inter.mp hq
      have u := h.2.2.2 _ ps _ qt
      exact (hp.2.1 _ hg).2.2 p pg q qg (fun eq => u.different.1 (congrArg Prod.fst eq)) u
    omega
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
  have le := (card_le_card (inter_subset_left : g ∩ T ⊆ g)).trans (hp.2.1 _ hg).2.1
  omega

end ArcChoices
