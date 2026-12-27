module
public import OrderlySplits.Halves
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem Smallest.no_bias (s : Smallest F A) (o : Closed F) (m : 2 < A.card)
    (r : hasSide F S) (t : hasSide F T) (i : Bisects A S) (j : Bisects A T)
    (a : 0 < Tile A S T) (b : 0 < Tile A S Tᶜ)
    (bias : Tile Aᶜ Sᶜ T < Tile Aᶜ S T) : False := by
  obtain ⟨c,d⟩ := tile_eq i.1 j.1
  obtain ⟨e,f⟩ := tile_eq i.2 j.2
  have k := tile_rows A S T
  have k' := tile_rows Aᶜ S T
  have w := i.1
  have v := i.2
  have p := card_parts A S
  have q := card_parts Aᶜ S
  have x := tile_depth A S T
  have y := tile_depth A S Tᶜ
  have h : Cross S T := by
    have := tile_depth A Sᶜ T
    have := tile_depth A Sᶜ Tᶜ
    unfold Cross
    omega
  have n : ¬hasSide F (S ∩ T) := by
    apply s.unbalanced o m
    all_goals simp only [← inter_assoc]; unfold Tile at *; omega
  have g := o.ratio h.grid (by rwa [grid_row]) (by rwa [grid_col]) n
  have := s.le
  have z := (h.missing o r t n).1
  have u := card_parts A ((S ∩ T) ∪ (Sᶜ ∩ Tᶜ))
  have u' := card_parts Aᶜ ((S ∩ T) ∪ (Sᶜ ∩ Tᶜ))
  rw [tile_diag] at u u'
  have cr : Cross A ((S ∩ T) ∪ (Sᶜ ∩ Tᶜ)) := by
    rw [Cross,tile_diag,tile_diag];omega
  have l := (s.bisects o m z cr).2
  rw [tile_diag] at l
  omega

theorem Smallest.pair (s : Smallest F A) (b : basis F) (o : Closed F) : A.card = 2 := by
  have := s.inner
  by_contra ne
  have m : 2 < A.card := by omega
  obtain ⟨S,r,h⟩ := b.cross s.inner s.outer
  have i := s.bisects o m r h
  have u := i.1
  have := card_parts A S
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp (show 1 < (A ∩ S).card by omega)
  obtain ⟨ax,sx⟩ := mem_inter.mp hx
  obtain ⟨ay,_⟩ := mem_inter.mp hy
  obtain ⟨T,t,sep,diff⟩ := b.distinguish (B := Aᶜ ∩ S) (C := Aᶜ ∩ Sᶜ) n
    (by simp [ax]) (by simp [ax]) (by simp [ay]) (card_pos.mp h.2.2.1)
    (by rw [disjoint_left];simp only [mem_inter,mem_compl];tauto) i.2
  have a : 0 < Tile A S T := by
    rw [Tile,card_pos]
    by_cases v : x ∈ T
    · exact ⟨x,mem_inter.mpr ⟨hx,v⟩⟩
    exact ⟨y,mem_inter.mpr ⟨hy,by tauto⟩⟩
  have a' : 0 < Tile A S Tᶜ := by
    rw [Tile,card_pos]
    by_cases v : x ∈ T
    · exact ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr (by tauto)⟩⟩
    exact ⟨x,mem_inter.mpr ⟨hx,mem_compl.mpr v⟩⟩
  change Tile Aᶜ S T ≠ Tile Aᶜ Sᶜ T at diff
  have cr : Cross A T := by
    have := tile_cols A S T
    have := tile_cols A S Tᶜ
    have := tile_cols Aᶜ S T
    have := tile_cols Aᶜ S Tᶜ
    have := tile_rows Aᶜ S T
    have := tile_rows Aᶜ Sᶜ T
    have := i.2
    unfold Cross
    omega
  have t' : hasSide F T := .inl t
  have j := s.bisects o m t' cr
  rcases lt_or_gt_of_ne diff with e|e
  · have i' : Bisects A Sᶜ := by
      simp only [Bisects,compl_compl];exact ⟨i.1.symm,i.2.symm⟩
    obtain ⟨v,w⟩ := tile_eq i.1 j.1
    exact s.no_bias o m r.other t' i' j (w ▸ a') (v ▸ a) (by rwa [compl_compl])
  exact s.no_bias o m r t' i j a a' e

theorem basis.pair (b : basis F) (o : Closed F) (l : 4 ≤ Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ hasSide F {x,y} := by
  obtain ⟨A,s⟩ := b.smallest l
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (s.pair b o)
  exact ⟨x,y,n,s.side⟩

end OrderlySplits
