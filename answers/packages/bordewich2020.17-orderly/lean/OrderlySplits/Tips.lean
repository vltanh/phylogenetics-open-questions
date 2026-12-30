module
public import OrderlySplits.Swap
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem swap_separation (b : basis F) (o : Closed F) (p : partition4 {x} {y} B C)
    (r : pairings F {x} {y} B) (t : hasSide F T) (hx : x ∈ T) (hy : y ∉ T)
    (i : 0 < (B ∩ T).card) (j : 0 < (B ∩ Tᶜ).card)
    (k : (C ∩ T).card ≤ (B ∩ T).card) : False := by
  have a : T ∩ ({x} ∪ B) = {x} ∪ (B ∩ T) := by
    ext z;simp only [mem_inter,mem_union,mem_singleton];grind
  have c : T ∩ ({x} ∪ B)ᶜ = C ∩ T := by
    ext z;have := tip_info p z
    simp only [mem_inter,mem_union,mem_singleton,mem_compl];grind
  have m : (T ∩ ({x} ∪ B)).card = 1 + (B ∩ T).card := by
    rw [a,card_union_of_disjoint,card_singleton]
    have := tip_info p x
    rw [disjoint_left];simp only [mem_inter,mem_singleton];grind
  have := card_parts B T
  apply swap_strip b o p r inter_subset_left i (by omega)
  by_cases z : (C ∩ T).card = 0
  · rw [← a]
    simpa only [c,card_eq_zero.mp z,union_empty] using
      (show hasSide F (T ∩ ({x} ∪ B) ∪ T ∩ ({x} ∪ B)ᶜ) by rwa [grid_row])
  have h : Cross T ({x} ∪ B) := by
    have e : Tᶜ ∩ ({x} ∪ B) = B ∩ Tᶜ := by
      ext z;simp only [mem_inter,mem_union,mem_singleton,mem_compl];grind
    rw [Cross,m,c,e]
    refine ⟨by omega,by omega,j,card_pos.mpr ⟨y,?_⟩⟩
    have := tip_info p y
    simp only [mem_inter,mem_compl,mem_union,mem_singleton];grind
  rw [← a]
  by_contra n
  have l := o.ratio h.grid (by rwa [grid_row]) (by rw [grid_col];exact r.2.1) n
  rw [m,c] at l
  omega

def NoSwap (F : System α) (x y : α) :=
  ∀ ⦃B C : Finset α⦄, partition4 {x} {y} B C → pairings F {x} {y} B → False

theorem basis.noSwap (b : basis F) (o : Closed F) (l : 5 ≤ Fintype.card α)
    (x y : α) : NoSwap F x y := by
  intro B C p r
  have g : x ≠ y := by have := tip_info p x;tauto
  have e := swap_equal b o p r
  have z := part_compl p
  have sz := congrArg card z
  rw [card_compl,card_union_of_disjoint p.2.2.2.2.2.1,card_singleton,card_singleton,
    card_union_of_disjoint p.2.2.2.2.2.2.2.2.2.2] at sz
  obtain ⟨a,ha,c,hc,n⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have ax : a ≠ x ∧ a ≠ y := by have := tip_info p a;tauto
  have cx : c ≠ x ∧ c ≠ y := by have := tip_info p c;tauto
  obtain ⟨T,h,t,s⟩ := b.separate g n ax.1.symm cx.1.symm ax.2.symm
  have k : 0 < (B ∩ T).card := by
    rw [card_pos];by_cases g : a ∈ T
    · exact ⟨a,mem_inter.mpr ⟨ha,g⟩⟩
    exact ⟨c,mem_inter.mpr ⟨hc,by tauto⟩⟩
  have j : 0 < (B ∩ Tᶜ).card := by
    rw [card_pos];by_cases g : a ∈ T
    · exact ⟨c,mem_inter.mpr ⟨hc,mem_compl.mpr (by tauto)⟩⟩
    exact ⟨a,mem_inter.mpr ⟨ha,mem_compl.mpr g⟩⟩
  have p' : partition4 {y} {x} B C := part_flip (part_turn p)
  have r' : pairings F {y} {x} B := ⟨by rw [union_comm];exact r.1,r.2.2,r.2.1⟩
  have t' : hasSide F T := .inl h
  by_cases d : (C ∩ T).card ≤ (B ∩ T).card
  · by_cases f : x ∈ T
    · exact swap_separation b o p r t' f (by tauto) k j d
    exact swap_separation b o p' r' t' (by tauto) f k j d
  have := card_parts B T
  have := card_parts C T
  have m : (C ∩ Tᶜ).card ≤ (B ∩ Tᶜ).card := by omega
  by_cases f : x ∈ T
  · exact swap_separation b o p' r' t'.other (mem_compl.mpr (by tauto))
      (by simp [f]) j (by rwa [compl_compl]) m
  exact swap_separation b o p r t'.other (mem_compl.mpr f)
    (by rw [mem_compl];tauto) j (by rwa [compl_compl]) m

end OrderlySplits
