module
public import OrderlySplits.Span
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem card_parts (A R : Finset α) : (A ∩ R).card + (A ∩ Rᶜ).card = A.card := by
  rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff]

theorem card_cols (A R : Finset α) : (A ∩ R).card + (Aᶜ ∩ R).card = R.card := by
  rw [inter_comm,inter_comm Aᶜ,card_parts]

def Cross (A R : Finset α) :=
  0 < (A ∩ R).card ∧ 0 < (A ∩ Rᶜ).card ∧ 0 < (Aᶜ ∩ R).card ∧ 0 < (Aᶜ ∩ Rᶜ).card

theorem Cross.grid (h : Cross A S) :
    partition4 (A ∩ S) (A ∩ Sᶜ) (Aᶜ ∩ S) (Aᶜ ∩ Sᶜ) := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨card_pos.mp a,card_pos.mp b,card_pos.mp c,card_pos.mp d,?_,?_,?_,?_,?_,?_,?_⟩
  · ext;simp only [mem_inter,mem_union,mem_compl,mem_univ];tauto
  all_goals rw [disjoint_left];simp only [mem_inter,mem_compl];tauto

theorem Cross.flip (h : Cross A S) : Cross A Sᶜ := by
  simp only [Cross,compl_compl];exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem grid_row (A S : Finset α) : (A ∩ S) ∪ (A ∩ Sᶜ) = A := by
  ext;simp only [mem_inter,mem_union,mem_compl];tauto

theorem grid_col (A S : Finset α) : (A ∩ S) ∪ (Aᶜ ∩ S) = S := by
  rw [inter_comm,inter_comm Aᶜ,grid_row]

theorem Cross.missing (h : Cross A S) (o : Closed F) (a : hasSide F A) (t : hasSide F S)
    (n : ¬hasSide F (A ∩ S)) :
    hasSide F ((A ∩ S) ∪ (Aᶜ ∩ Sᶜ)) ∧
    (A ∩ S).card * (Aᶜ ∩ Sᶜ).card ≤ (A ∩ Sᶜ).card * (Aᶜ ∩ S).card :=
  o h.grid (by rwa [grid_row]) (by rwa [grid_col]) n

theorem Cross.heavy (h : Cross A S) (o : Closed F) (a : hasSide F A) (t : hasSide F S)
    (e : (A ∩ Sᶜ).card * (Aᶜ ∩ S).card < (A ∩ S).card * (Aᶜ ∩ Sᶜ).card) :
    hasSide F (A ∩ S) :=
  by_contra fun n => e.not_ge (h.missing o a t n).2

theorem basis.cross (b : basis F) (h : 1 < A.card) (k : 1 < Aᶜ.card) :
    ∃ R, hasSide F R ∧ Cross A R := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
  obtain ⟨z,hz,w,hw,m⟩ := one_lt_card.mp k
  obtain ⟨R,r,s,t⟩ := b.separate n m
    (fun e => mem_compl.mp hz (e ▸ hx)) (fun e => mem_compl.mp hw (e ▸ hx))
    (fun e => mem_compl.mp hz (e ▸ hy))
  have halves {X : Finset α} {v u : α} (i : v ∈ X) (j : u ∈ X)
      (p : ¬(v ∈ R ↔ u ∈ R)) : 0 < (X ∩ R).card ∧ 0 < (X ∩ Rᶜ).card := by
    rw [card_pos,card_pos]
    by_cases g : v ∈ R
    · exact ⟨⟨v,mem_inter.mpr ⟨i,g⟩⟩,⟨u,mem_inter.mpr ⟨j,mem_compl.mpr (by tauto)⟩⟩⟩
    exact ⟨⟨u,mem_inter.mpr ⟨j,by tauto⟩⟩,⟨v,mem_inter.mpr ⟨i,mem_compl.mpr g⟩⟩⟩
  exact ⟨R,.inl r,(halves hx hy s).1,(halves hx hy s).2,halves hz hw t⟩

structure Smallest (F : System α) (A : Finset α) : Prop where
  side : hasSide F A
  inner : 1 < A.card
  outer : 1 < Aᶜ.card
  least : ∀ {S}, hasSide F S → 1 < S.card → 1 < Sᶜ.card → A.card ≤ S.card

theorem basis.smallest (b : basis F) (l : 4 ≤ Fintype.card α) :
    ∃ A, Smallest F A := by
  obtain ⟨x,_,y,_,ne⟩ := one_lt_card.mp (show 1 < (univ : Finset α).card by
    rw [card_univ];omega)
  obtain ⟨R,s,h⟩ := b.cross (A := {x,y}) (by rw [card_pair ne];decide)
    (by rw [card_compl,card_pair ne];omega)
  let G := (univ : System α).filter fun A => hasSide F A ∧ 1 < A.card ∧ 1 < Aᶜ.card
  have i : R ∈ G := by
    obtain ⟨a,c,d,e⟩ := h
    have := card_cols ({x,y} : Finset α) R
    have := card_cols ({x,y} : Finset α) Rᶜ
    exact mem_filter.mpr ⟨mem_univ _,s,by omega,by omega⟩
  obtain ⟨A,m,h⟩ := exists_min_image G card ⟨R,i⟩
  obtain ⟨_,a,k,j⟩ := mem_filter.mp m
  exact ⟨A,a,k,j,fun {S} t p q => h S (mem_filter.mpr ⟨mem_univ _,t,p,q⟩)⟩

end OrderlySplits
