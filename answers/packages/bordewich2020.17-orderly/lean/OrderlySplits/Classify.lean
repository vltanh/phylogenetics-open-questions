module
public import OrderlySplits.Arcs
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem Frame.comparison {p : Positions α} {u v a b : α} (r : Frame F v p)
    {D : α → α → ℝ} (d : inCone F D)
    (h : (p a ≤ p b ∧ p b ≤ p u) ∨ (p u ≤ p b ∧ p b ≤ p a)) :
    D a v - D a u ≤ D b v - D b u := by
  obtain ⟨w,g,rfl⟩ := d
  simp only [weighted,← sum_sub_distrib]
  apply sum_le_sum
  intro S s
  rw [← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (g S s)
  obtain ⟨T,t,k,i⟩ := r.orient (A := S) (.inl s)
  rw [t]
  have e : a ∈ T → u ∈ T → b ∈ T := by
    intro l m
    rcases h with q|q
    · exact i _ l _ m b q.1 q.2
    exact i _ m _ l b q.1 q.2
  simp only [cut]
  split_ifs <;> first | norm_num1; done | tauto

theorem basis.orderly_of_circular (b : basis F) (c : circular F) : orderly F := by
  intro D d
  have h : delta D = ∑ u : α, ∑ v ∈ univ.erase u, cut (strictSide D u v) := by
    funext x y;simp only [delta,point]
  rw [h]
  apply inCone.sum
  intro u _
  apply inCone.sum
  intro v _
  obtain ⟨p,r⟩ := c.rotate v
  by_cases n : (strictSide D u v).Nonempty
  · apply hasSide.cone
    apply r.full b _ n
    · intro a m z k w i j
      simp only [strictSide,mem_filter,mem_univ,true_and] at m k ⊢
      rcases le_total (p w) (p u) with e|e
      · have := r.comparison d (Or.inl ⟨i,e⟩)
        linarith
      have := r.comparison d (Or.inr ⟨e,j⟩)
      linarith
    simp only [strictSide,mem_filter,mem_univ,true_and,not_lt]
    obtain ⟨w,f,rfl⟩ := d
    simp only [weighted,cut_same,mul_zero,sum_const_zero]
    exact sum_nonneg fun S t => mul_nonneg (f _ t) (cut_nonneg ..)
  rw [not_nonempty_iff_eq_empty.mp n,cut_empty]
  exact inCone.zero _

theorem classification_large (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α) :
    orderly F ↔ circular F :=
  ⟨fun o => hb.circular_of_closed o.closed lo,hb.orderly_of_circular⟩

theorem closure_test (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α) :
    orderly F ↔ Closed F :=
  ⟨orderly.closed,fun h => hb.orderly_of_circular (hb.circular_of_closed h lo)⟩

theorem through_eleven (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α)
    (_hi : Fintype.card α ≤ 11) : orderly F ↔ circular F :=
  classification_large F hb lo

theorem bad_quartet (F : System α) (hb : basis F) (large : 5 ≤ Fintype.card α)
    (ho : orderly F) (nc : ¬circular F) :
    ∃ Q : Finset α, Q.card = 4 ∧ (restrictedTypes F Q).card = 7 :=
  (nc (hb.circular_of_closed ho.closed large)).elim

theorem small_sides (F : System α) (hb : basis F) (large : 6 ≤ Fintype.card α)
    (h : ∀ A ∈ F, min A.card (univ \ A).card ≤ 2) : ¬orderly F := by
  intro o
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨p,r⟩ := (hb.circular_of_closed o.closed (by omega)).rotate x
  let a : Fin (Fintype.card α) := ⟨3,by omega⟩
  let S := (Iio a).image p.symm
  have m (z : α) : z ∈ S ↔ p z < a := by simp [S,Equiv.symm_apply_eq]
  have f : S.card = 3 := by
    unfold S;rw [card_image_of_injective _ p.symm.injective,Fin.card_Iio]
  have e : 2 < Sᶜ.card := by rw [card_compl,f];omega
  have k : x ∉ Sᶜ := by
    rw [mem_compl,not_not,m]
    have := r.1 (p.symm ⟨0,by omega⟩)
    rw [p.apply_symm_apply] at this
    exact this.trans_lt (show (⟨0,by omega⟩ : Fin (Fintype.card α)) < a from
      (show (0:ℕ) < 3 by decide))
  have i : intervalIn p Sᶜ := by
    intro u l v _ w j _
    rw [mem_compl,m,not_lt] at l ⊢
    exact l.trans j
  rcases r.full hb k (card_pos.mp (by omega)) i with g|g
  · have d : min Sᶜ.card Sᶜᶜ.card ≤ 2 := h _ g
    rw [compl_compl] at d;omega
  change Sᶜᶜ ∈ F at g
  rw [compl_compl] at g
  have d : min S.card Sᶜ.card ≤ 2 := h _ g
  omega

end OrderlySplits
