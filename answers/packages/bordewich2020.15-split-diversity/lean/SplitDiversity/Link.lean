module
public import SplitDiversity.Stars
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset

variable {α : Type} [DecidableEq α]
    {A B : Finset α} {R : Finset (Finset α)} {E : Finset (α × α)}

def Joins (E : Finset (α × α)) (U : Finset α) :=
  ∃ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U

def Connects (R : Finset (Finset α)) (A B : Finset α) (E : Finset (α × α)) :=
  ∀ U ∈ R, (A ∩ U).Nonempty → (B ∩ U).Nonempty → Joins E U

theorem thin [Fintype α] (w : Weak univ R) (A B : Finset α)
    :
    ∃ E ⊆ A ×ˢ B, Connects R A B E ∧ ∀ b, (E.filter fun p => p.2 = b).card ≤ 2 := by
  let H := ((A ×ˢ B).powerset).filter (Connects R A B)
  have full : A ×ˢ B ∈ H := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    rintro U _ ⟨x,m⟩ ⟨y,n⟩
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨c,d⟩ := mem_inter.mp n
    exact ⟨(x,y),mem_product.mpr ⟨a,c⟩,b,d⟩
  obtain ⟨E,m,minimal⟩ := exists_min_image H Finset.card ⟨_,full⟩
  obtain ⟨z,h⟩ := mem_filter.mp m
  have sub := mem_powerset.mp z
  have private_row (p) (mp : p ∈ E) :
      ∃ U ∈ R, p.1 ∈ U ∧ p.2 ∈ U ∧ ∀ q ∈ E, q ≠ p → q.2 = p.2 → q.1 ∉ U := by
    have u : ¬ Connects R A B (E.erase p) := by
      intro g
      have le := minimal _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),g⟩)
      exact le.not_gt (card_erase_lt_of_mem mp)
    unfold Connects at u
    push Not at u
    obtain ⟨U,r,a,b,bad⟩ := u
    obtain ⟨q,mq,x,y⟩ := h U r a b
    have eq : q = p := by
      by_contra ne
      exact bad ⟨q,mem_erase.mpr ⟨ne,mq⟩,x,y⟩
    subst q
    refine ⟨U,r,x,y,?_⟩
    intro q j n k c
    exact bad ⟨q,mem_erase.mpr ⟨n,j⟩,c,k.symm ▸ y⟩
  refine ⟨E,sub,h,?_⟩
  intro b
  by_contra! fail
  obtain ⟨p,a,q,c,r,d,neq,ner,nqr⟩ := two_lt_card.mp fail
  obtain ⟨mp,pb⟩ := mem_filter.mp a
  obtain ⟨mq,qb⟩ := mem_filter.mp c
  obtain ⟨mr,rb⟩ := mem_filter.mp d
  obtain ⟨U,u,g,i,k⟩ := private_row _ mp
  obtain ⟨V,v,f,j,l⟩ := private_row _ mq
  obtain ⟨W,s,o,t,y⟩ := private_row _ mr
  rw [pb] at i
  rw [qb] at j
  rw [rb] at t
  exact forbidden w (mem_univ b) (mem_univ p.1) (mem_univ q.1) (mem_univ r.1)
    ⟨U,u,.inl ⟨i,g,k q mq neq.symm (by rw [pb,qb]),k r mr ner.symm (by rw [rb,pb])⟩⟩
    ⟨V,v,.inl ⟨j,f,l p mp neq (by rw [pb,qb]),l r mr nqr.symm (by rw [rb,qb])⟩⟩
    ⟨W,s,.inl ⟨t,o,y p mp ner (by rw [pb,rb]),y q mq nqr (by rw [qb,rb])⟩⟩

end SplitDiversity
