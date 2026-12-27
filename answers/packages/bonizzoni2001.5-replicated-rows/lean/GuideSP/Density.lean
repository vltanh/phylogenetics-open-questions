module
public import GuideSP.Collision
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

theorem squareColumn [Fintype A] (p : I → ℝ) (hp : Law p) (d : A → A → ℝ) (hd : Dist d)
    (x : I → A) (u : A) (t : ℝ) :
    col p d x + 4*t*reach p d x u ≤ 2*reach p d x u + 2*t^2 * ∑ a, d u a := by
  have h : 2*t*reach p d x u ≤ saving p d x u + t^2 * ∑ a, d u a := by
    unfold reach
    rw [← hist_sum p x (d u),hist_sq,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    nlinarith [mul_nonneg (sq_nonneg (hist p x a-t)) (hd.nonneg u a)]
  linarith [penalty p hp d hd x u]

theorem occupied {C : Type} [Fintype C] [Fintype A] (p : I → ℝ) (hp : Law p)
    (d : A → A → ℝ) (hd : Dist d) (x : C → I → A) (u : C → A) (gap : A) (t : ℝ) :
    (∑ c, col p d (x c)) +
      4*t*(∑ c, if u c = gap then 0 else reach p d (x c) (u c)) ≤
    2*(∑ c, reach p d (x c) (u c)) +
      2*t^2*(∑ c, if u c = gap then 0 else ∑ a, d (u c) a) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  split_ifs
  · have h : 0 ≤ saving p d (x c) (u c) := by
      unfold saving
      apply sum_nonneg
      intro i _
      apply mul_nonneg (hp.nonneg i)
      apply mul_nonneg _ (hd.nonneg _ _)
      exact sum_nonneg fun j _ => by split_ifs; exact hp.nonneg j;exact le_rfl
    linarith [penalty p hp d hd (x c) (u c)]
  exact squareColumn p hp d hd _ _ t

theorem directions (p : I → ℝ) (hp : Law p) (d f : I → I → ℝ)
    (cover : ∀ i j, d i j ≤ f i j + f j i) :
    pairs p d ≤ 2 * pairs p f := by
  have h := pairs_le hp cover
  simp only [pairs,add_avg] at h
  have h' := avg_swap (p := p) f
  unfold pairs at *
  linarith

theorem density (p : I → ℝ) (hp : Law p) (d f : I → I → ℝ) (h : I → ℝ)
    (cover : ∀ i j, d i j ≤ f i j + f j i)
    (out : ℝ) (positive : 0 < avg p h) (w : 0 ≤ pairs p d)
    (bill : ∀ i (t : ℝ), out + 4*t*avg p (f i) ≤ 2*avg p (d i) + 2*t^2*h i) :
    out ≤ 2*pairs p d - (pairs p d)^2 / (2*avg p h) := by
  let t := pairs p d / (2*avg p h)
  have a := avg_mono hp (fun i => bill i t)
  simp only [add_avg,mul_avg,avg_const hp] at a
  have b := mul_le_mul_of_nonneg_left (directions p hp d f cover)
    (show 0 ≤ t by unfold t;positivity)
  have e : out ≤ 2*pairs p d - 2*t*pairs p d + 2*t^2*avg p h := by
    unfold pairs at *
    linarith
  apply e.trans_eq
  unfold t
  field_simp
  ring

end GuideSP
