module
public import Polymorphism.Clock
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I]

lemma truncation (Q : Matrix I I ℝ) {r t : ℝ} (j : ℕ)
    (hq : stochasticGenerator Q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(Q i i) ≤ r) (x : I) (f : I → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ avg (kernel Q r t) f x - ∑ y, transitionPartial Q r t j x y * f y ∧
      avg (kernel Q r t) f x - ∑ y, transitionPartial Q r t j x y * f y ≤ omittedMass (r*t) j := by
  have hp (i : ℕ) : transitionTerm Q r i ∈ Matrix.rowStochastic ℝ I :=
    pow_mem (stochasticStep hq hr hexit) i
  let g := fun i => poissonMass (r*t) i * avg (transitionTerm Q r i) f x
  have gs : HasSum g (avg (kernel Q r t) f x) := avg_series Q hr t x f
  have eq : ∑ y, transitionPartial Q r t j x y * f y = ∑ i ∈ range (j+1), g i := by
    simp only [transitionPartial,sum_mul,g,avg,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [eq]
  have lo (i : ℕ) : 0 ≤ g i := mul_nonneg (massPos (mul_nonneg hr.le ht) _)
    (sum_nonneg fun y _ =>
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hp i)) (hf y).1)
  have hi (i : ℕ) : g i ≤ poissonMass (r*t) i :=
    mul_le_of_le_one_right (massPos (mul_nonneg hr.le ht) _) (avgBound (hp i) x f fun y => (hf y).2)
  constructor
  · rw [← gs.tsum_eq]
    exact sub_nonneg.mpr (gs.summable.sum_le_tsum _ (fun i _ => lo i))
  have tail := (massOne (r*t)).sub gs
  have b := tail.summable.sum_le_tsum (range (j+1)) (fun i _ => sub_nonneg.mpr (hi i))
  rw [tail.tsum_eq] at b
  simp only [sum_sub_distrib] at b
  unfold omittedMass
  linarith

lemma payError {P : Matrix I I ℝ} (hp : P ∈ Matrix.rowStochastic ℝ I)
    (x : I) {f g : I → ℝ} {ε : ℝ} (h : ∀ y, g y ≤ f y ∧ f y - g y ≤ ε) :
    avg P g x ≤ avg P f x ∧ avg P f x - avg P g x ≤ ε := by
  have pos : ∀ i j, 0 ≤ P i j := fun _ _ => Matrix.nonneg_of_mem_rowStochastic hp
  refine ⟨avg_mono pos (fun y => (h y).1) x,?_⟩
  unfold avg
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ y, P x y * ε := sum_le_sum fun y _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h y).2 (pos x y)
    _ = ε := by rw [← sum_mul,Matrix.sum_row_of_mem_rowStochastic hp,one_mul]

lemma averageStrict {α β : Type} {A : Finset α} {B : Finset β}
    (ha : A.Nonempty) (hb : B.Nonempty) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a ∈ A, ∀ b ∈ B, f a < g b) :
    (∑ a ∈ A, f a) / A.card < (∑ b ∈ B, g b) / B.card := by
  have na := card_pos.mpr ha
  have nb := card_pos.mpr hb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have m := sum_lt_sum_of_nonempty ha fun a ea =>
    sum_lt_sum_of_nonempty hb fun b eb => h a ea b eb
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at m
  simpa only [mul_comm] using m

end Polymorphism
