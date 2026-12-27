module
public import GapCut.Defs
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {V E A : Type} [Fintype V] [Fintype E] (x y : V → A) (u v : E → V)

theorem cap (a : A) : size x y a ≤ (Fintype.card V : ℝ) + collide x y := by
  have t : ∑ i, (eqv a (x i) + eqv a (y i)) ≤ ∑ i, (1 + eqv (x i) (y i)) := by
    apply sum_le_sum
    intro i _
    unfold eqv
    split_ifs with p q r <;> norm_num
    exact r (p.symm.trans q)
  simpa [size, rows, collide, sum_add_distrib] using t

theorem budget :
    ∑ i, ((Fintype.card V : ℝ)-size x y (x i)+collide x y) ≤ spread x y := by
  unfold spread rows
  apply sum_le_sum
  intro i _
  linarith [cap x y (y i)]

theorem distinct (a : A) :
    rows x y (fun b => 1 - eqv a b) = 2*(Fintype.card V : ℝ)-size x y a := by
  simp only [rows, size, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem exactBudget (g : ℝ) :
    gap x y g + 2*g*(Fintype.card V : ℝ)*collide x y =
    2*g*(Fintype.card V : ℝ)^2 + g*spread x y := by
  unfold gap spread
  simp_rw [distinct]
  simp only [rows, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem opposites (z : V → Bool) : collide z (fun i => !(z i)) = 0 ∧
    ∀ a, size z (fun i => !(z i)) a = (Fintype.card V : ℝ) := by
  constructor
  · apply sum_eq_zero
    intro i _
    cases h : z i <;> simp [eqv,h]
  intro a
  have h : ∀ i, eqv a (z i) + eqv a (!(z i)) = 1 := by
    intro i
    cases a <;> cases z i <;> norm_num [eqv]
  simp [size, rows, h]

theorem attainable (z : V → Bool) (g B : ℝ) :
    lower u v z (fun i => !(z i)) g B = bench u v z g B := by
  obtain ⟨c,s⟩ := opposites z
  unfold lower bench
  rw [exactBudget]
  simp only [spread, s, c, sub_self, add_zero]
  simp [rows]

end GapCut
