module
public import FairLCS.Main
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

theorem size {n : ℕ} (x : Cube (Pos n)) : lcs x ≤ n := by
  obtain ⟨s,h,e⟩ := attain x
  rw [e]
  apply le_trans _ (show (univ : Finset (Fin n)).card ≤ n by simp)
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  intro p hp q hq eq
  by_contra ne
  have ord := h.2 p hp q hq ne
  omega

theorem positive {n : ℕ} (x : Cube (Pos n)) :
    0 < lcs x ↔ ∃ i j, x (false,i) = x (true,j) := by
  constructor
  · obtain ⟨s,h,e⟩ := attain x
    rw [e]
    intro a
    obtain ⟨p,hp⟩ := card_pos.mp a
    exact ⟨_,_,h.1 p hp⟩
  · rintro ⟨i,j,h⟩
    have e : Valid x {(i,j)} := by simp [Valid,h]
    have a := maximal e
    simp at a
    omega

theorem two (x : Cube (Pos 2)) :
    1 < lcs x ↔ x (false,0) = x (true,0) ∧ x (false,1) = x (true,1) := by
  constructor
  · obtain ⟨s,h,e⟩ := attain x
    rw [e]
    intro a
    obtain ⟨⟨i,j⟩,hp,⟨u,v⟩,hq,ne⟩ := one_lt_card.mp a
    have ord := h.2 _ hp _ hq ne
    have hp' := h.1 _ hp
    have hq' := h.1 _ hq
    dsimp at ord hp' hq'
    rcases ord with l | l
    · rw [show i = 0 by omega, show j = 0 by omega] at hp'
      rw [show u = 1 by omega, show v = 1 by omega] at hq'
      exact ⟨hp',hq'⟩
    · rw [show i = 1 by omega, show j = 1 by omega] at hp'
      rw [show u = 0 by omega, show v = 0 by omega] at hq'
      exact ⟨hq',hp'⟩
  · rintro ⟨a,b⟩
    have h : Valid x {(0,0),(1,1)} := by
      simp [Valid,a,b]
    have a := maximal h
    simp at a
    omega

def bits : (Bool × Bool × Bool × Bool) ≃ Cube (Pos 2) where
  toFun t p := if p.1 then (if p.2 = 0 then t.2.2.1 else t.2.2.2)
    else (if p.2 = 0 then t.1 else t.2.1)
  invFun x := (x (false,0), x (false,1), x (true,0), x (true,1))
  left_inv := by intro t; simp
  right_inv := by
    intro x
    ext ⟨b,i⟩
    cases b <;> fin_cases i <;> simp

theorem valueTwo (x : Cube (Pos 2)) :
    score 2 x = if x (false,0) = x (true,0) ∧ x (false,1) = x (true,1)
    then 2 else if x (false,0) = x (true,0) ∨ x (false,0) = x (true,1) ∨
      x (false,1) = x (true,0) ∨ x (false,1) = x (true,1) then 1 else 0 := by
  have pos := positive x
  simp only [Fin.exists_fin_two] at pos
  have exactTwo := two x
  have bound := size x
  unfold score
  split_ifs
  · rw [show lcs x = 2 by grind]; norm_num
  · rw [show lcs x = 1 by grind]; norm_num
  · rw [show lcs x = 0 by grind]; norm_num

theorem lengthTwo : variance (score 2) = 23 / 64 := by
  have avg (f : Cube (Pos 2) → ℝ) :
      av f = (∑ t, f (bits t)) / 16 := by
    rw [bits.sum_comp]
    unfold av
    congr 1
    congr 1
    ext
    simp
  have mean : av (score 2) = 9 / 8 := by
    rw [avg]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, valueTwo, bits]
  unfold variance
  rw [mean, avg]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, valueTwo, bits]

def singleBits : (Bool × Bool) ≃ Cube (Pos 1) where
  toFun t p := if p.1 then t.2 else t.1
  invFun x := (x (false,0), x (true,0))
  left_inv := by intro t; simp
  right_inv := by
    intro x
    ext ⟨b,i⟩
    cases b <;> fin_cases i <;> simp

theorem lengthOne : variance (score 1) = 1/4 := by
  have form (x : Cube (Pos 1)) :
      score 1 x = if x (false,0) = x (true,0) then 1 else 0 := by
    have pos := positive x
    simp at pos
    have bound := size x
    unfold score
    split
    · rw [show lcs x = 1 by grind]; norm_num
    · rw [show lcs x = 0 by grind]; norm_num
  have avg (f : Cube (Pos 1) → ℝ) :
      av f = (∑ t, f (singleBits t)) / 4 := by
    rw [singleBits.sum_comp]
    unfold av
    congr 1
    congr 1
    ext
    simp
  have mean : av (score 1) = 1/2 := by
    rw [avg, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, form, singleBits]
  unfold variance
  rw [mean, avg]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, form, singleBits]

theorem bound (n : ℕ) (big : 2 ≤ n) : variance (score n) ≤ 37 * n / 160 := by
  by_cases e : n = 2
  · subst n
    rw [lengthTwo]
    norm_num
  exact improved n (by omega)

end FairLCS
