module
public import OrderlySplits.Grid
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem Smallest.le (s : Smallest F A) : A.card ≤ Aᶜ.card :=
  s.least s.side.other s.outer (by rw [compl_compl];exact s.inner)

theorem Smallest.absent (s : Smallest F A) (h : Cross A T) (k : 1 < (A ∩ T).card) :
    ¬hasSide F (A ∩ T) := by
  intro p
  have l := s.least p k (s.outer.trans_le (card_le_card (show Aᶜ ⊆ (A ∩ T)ᶜ by
    intro x m;simp only [mem_compl,mem_inter] at *;tauto)))
  have := card_parts A T
  have := h.2.1
  omega

def Bisects (A T : Finset α) :=
  (A ∩ T).card = (A ∩ Tᶜ).card ∧ (Aᶜ ∩ T).card = (Aᶜ ∩ Tᶜ).card

theorem Smallest.bisects (s : Smallest F A) (o : Closed F) (m : 2 < A.card)
    (t : hasSide F T) (h : Cross A T) : Bisects A T := by
  have i := card_parts A T
  have u : (A ∩ T).card ≤ (A ∩ Tᶜ).card := by
    by_contra! n
    exact n.not_ge (o.ratio h.grid (by rw [grid_row];exact s.side)
      (by rwa [grid_col]) (s.absent h (by omega)))
  have v : (A ∩ T).card = (A ∩ Tᶜ).card := by
    have l := o.ratio h.flip.grid (by rw [grid_row];exact s.side)
      (by rw [grid_col];exact t.other) (s.absent h.flip (by omega))
    rw [compl_compl] at l
    exact u.antisymm l
  have p := (h.missing o s.side t (s.absent h (by omega))).2
  have q := (h.flip.missing o s.side t.other (s.absent h.flip (by omega))).2
  rw [compl_compl,← v] at q
  rw [← v] at p
  exact ⟨v,(le_of_mul_le_mul_left q h.1).antisymm (le_of_mul_le_mul_left p h.1)⟩

def Tile (A S T : Finset α) := (A ∩ S ∩ T).card

theorem tile_rows (A S T : Finset α) : Tile A S T + Tile A S Tᶜ = (A ∩ S).card :=
  card_parts (A ∩ S) T

theorem tile_cols (A S T : Finset α) : Tile A S T + Tile A Sᶜ T = (A ∩ T).card := by
  simpa only [Tile,inter_right_comm A T S,inter_right_comm A T Sᶜ] using card_parts (A ∩ T) S

theorem tile_depth (A S T : Finset α) : Tile A S T + Tile Aᶜ S T = (S ∩ T).card := by
  simp only [Tile,inter_assoc,card_cols]

theorem tile_diag (A S T : Finset α) :
    (A ∩ ((S ∩ T) ∪ (Sᶜ ∩ Tᶜ))).card = Tile A S T + Tile A Sᶜ Tᶜ := by
  unfold Tile
  rw [inter_union_distrib_left,← inter_assoc,← inter_assoc,card_union_of_disjoint]
  rw [disjoint_left];simp only [mem_inter,mem_compl];tauto

theorem tile_eq (s : (A ∩ S).card = (A ∩ Sᶜ).card)
    (t : (A ∩ T).card = (A ∩ Tᶜ).card) :
    Tile A S T = Tile A Sᶜ Tᶜ ∧ Tile A S Tᶜ = Tile A Sᶜ T := by
  have := tile_rows A S T
  have := tile_rows A Sᶜ T
  have := tile_cols A S T
  have := tile_cols A S Tᶜ
  omega

theorem Smallest.unbalanced (s : Smallest F A) (o : Closed F) (m : 2 < A.card)
    (p : 0 < (A ∩ T).card) (q : 2 * (A ∩ T).card < A.card)
    (r : 0 < (Aᶜ ∩ T).card) (l : (Aᶜ ∩ T).card < Aᶜ.card) : ¬hasSide F T := by
  intro t
  have := card_parts A T
  have := card_parts Aᶜ T
  have := (s.bisects o m t ⟨p,by omega,r,by omega⟩).1
  omega

end OrderlySplits
