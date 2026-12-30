module

public import StarGuide.Binary

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J] {r : ℕ}

theorem regular_size {a : X → J → Prop} (ha : regularTriples a) :
    Fintype.card J = Fintype.card X := by
  have hx (x : X) : ∑ j, mark (a x j) = 3 := (count_eq _).symm.trans (ha.2 x)
  have hj (j : J) : ∑ x, mark (a x j) = 3 :=
    (count_eq (fun x => a x j)).symm.trans (ha.1 j)
  have he := sum_comm (s := univ) (t := univ) (f := fun x j => mark (a x j))
  simp [hx,hj] at he
  omega

theorem total_edges (r : ℕ) (X J : Type) [Fintype X] [Fintype J] :
    blockCount r X J * r = Fintype.card (Layers r X J) * (r + 1) := by
  simp [blockCount]
  ring

theorem bit_width {a : X → J → Prop} (ha : regularTriples a) (hr : 3 ≤ r) :
    2 * slots r X J ≤ 3 * (blockCount r X J * r) := by
  have hs : Fintype.card (Sets r J) ≤ Fintype.card (Layers r X J) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,regular_size ha]
    nlinarith [Nat.mul_le_mul_right (Fintype.card X * (r - 3))
      (show 1 ≤ r by omega)]
  rw [total_edges]
  have hn := Nat.mul_le_mul_left (Fintype.card (Layers r X J)) hr
  unfold slots
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod _ (Fin _), Fintype.card_fin]
  nlinarith

theorem many_blocks [Nonempty X] (hr : 3 ≤ r) :
    3 ≤ blockCount r X J := by
  have hx : 0 < Fintype.card (X ⊕ J × Fin (r - 3)) := Fintype.card_pos
  unfold blockCount
  nlinarith

theorem instance_exists {a : X → J → Prop} (ha : regularTriples a) (hr : 3 ≤ r) :
    ∃ P : Instance r X J, represents P (extend r (pad r a)) := by
  exact represent_exists (extended_left (pad_uniform ha hr) hr) (total_edges r X J)

theorem exact_binary [Nonempty X] {a : X → J → Prop} (ha : regularTriples a)
    (hr : 3 ≤ r) {P : Instance r X J} (hp : represents P (extend r (pad r a)))
    (e : Layers r X J ⊕ Ends r (Layers r X J) (Sets r J) ≃ Fin (slots r X J)) :
    (∃ p A, bitScore p A (encode P e) ≤ binaryBase (blockCount r X J) r) ↔ exactCover a := by
  have hu := pad_uniform ha hr
  have hb := extended_balanced hu hr hp
  rw [binary_factor hb (many_blocks hr) hr e,line_factor_iff hb hr,extended_cover_iff hu hr hp,
    pad_iff a hr]

end

end StarGuide
