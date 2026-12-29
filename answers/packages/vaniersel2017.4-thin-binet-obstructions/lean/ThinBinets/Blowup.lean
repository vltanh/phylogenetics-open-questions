module

public import ThinBinets.Rectangles
public import ThinBinets.Blocks

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X] {k : ℕ}

theorem flatten_error {t : Plan X} {f g : X → ℕ} (h : Represents t f g) (hk : 0 < k)
    {w : Reward X} (b : Bounded w) :
    |score w t - boardScore w k f g| ≤ 2 * loss X k := by
  have point (x y : X) :
      |w x y (t.call x y) - w x y (flat k f g x y)| ≤
        collision k f x y + collision k g x y := by
    by_cases e : x = y
    · subst y
      simp [flat,comparePair,self_call,collision]
    obtain ⟨a₁,a₂⟩ := b x y (t.call x y)
    obtain ⟨b₁,b₂⟩ := b x y (flat k f g x y)
    by_cases a : block k f x = block k f y
    · simp [collision,e,a]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    by_cases d : block k g x = block k g y
    · simp [collision,e,a,d]
      rw [abs_le]
      constructor <;> linarith
    simp [collision,a,d,flat_ok h a d]
  unfold score boardScore
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have s := sum_le_sum (s:=univ) fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun y _ => point x y)
  simp only [sum_sub_distrib,sum_add_distrib] at s
  exact s.trans (by linarith [total_collision h.1 hk,total_collision h.2.1 hk])

variable {F : Type} [Field F] [Fintype F]

theorem board_error {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Reward X} {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y)) (hk : 0 < k)
    (f g : (X × Cloud F) → ℕ) :
    |boardScore (blow m) k f g - boardScore (liftWeight (Cloud F) w) k f g| ≤
      FieldSize X ^ 2 * ((k:ℝ)^4 * (FieldSize (Cloud F)^2 * errorRate δ F)) := by
  let a (x : X) (u : Cloud F) := cells f g (block_lt hk) (x,u)
  let E (x y : X) (u v : Cloud F) :=
      bit (m x y) (classify (a x u) (a y v)) (crossKey u v) - w x y (classify (a x u) (a y v))
  unfold boardScore
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib,Fintype.sum_prod_type (α₁:=X)]
  change |∑ x, ∑ u, ∑ y, ∑ v, E x y u v| ≤ _
  have e (x) : ∑ u, ∑ y, ∑ v, E x y u v = ∑ y, ∑ u, ∑ v, E x y u v := sum_comm
  simp only [e]
  rw [sq, mul_assoc]
  exact abs_mass fun x => abs_mass fun y => grid_rect pd big (close x y) (a x) (a y)

/-- `thm:distort` For every clone plan the difference between the integral and fractional scores has a uniform bound. -/
theorem distortion {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Reward X} (b : Bounded w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y))
    (hk : 0 < k) (t : Plan (X × Cloud F)) :
    |score (blow m) t - score (liftWeight (Cloud F) w) t| ≤
      FieldSize (Cloud F)^2 * price k δ X F := by
  obtain ⟨f,g,h⟩ := orders t
  have a : Bounded (blow m) := by
    intro x y c
    unfold blow bit
    split <;> norm_num
  have d : Bounded (liftWeight (Cloud F) w) := fun x y c => b x.1 y.1 c
  have e := abs_le.mp (board_error pd big close hk f g)
  have u := abs_le.mp (flatten_error h hk a)
  have v := abs_le.mp (flatten_error h hk d)
  have cost : FieldSize (Cloud F)^2 * price k δ X F =
      4 * loss (X × Cloud F) k +
      FieldSize X ^ 2 * ((k:ℝ)^4 * (FieldSize (Cloud F)^2 * errorRate δ F)) := by
    simp only [price,loss,FieldSize,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [cost,abs_le]
  constructor <;> linarith

end
end ThinBinets
