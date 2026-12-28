module

public import ThinBinets.Round
public import ThinBinets.Presentation

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem clone_sum (w : Reward (X × Y)) (t : Plan (X × Y)) :
    score w t = ∑ x : X, ∑ y : X, ∑ u : Y, ∑ v : Y, w (x,u) (y,v) (t.call (x,u) (y,v)) := by
  simp only [score, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_comm

/-- `lem:up` A plan pulled back over clone classes scales the fractional score by the squared class size. -/
theorem lift_plan (Y : Type) [Fintype Y] (w : Reward X) (t : Plan X) :
    score (liftWeight Y w) (t.pull Prod.fst) = FieldSize Y ^ 2 * score w t := by
  rw [clone_sum]
  simp only [score,plan_pull,liftWeight,sum_const,card_univ,nsmul_eq_mul,FieldSize,Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem clone_pair {x y : X} (ne : x ≠ y) (g : Y → Y → ℝ) :
    FieldSize Y ^ 2 * (∑ f : X → Y, g (f x) (f y)) =
      FieldSize (X → Y) * ∑ u, ∑ v, g u v := by
  let swap (p : (X → Y) × Y × Y) :=
    (update (update p.1 x p.2.1) y p.2.2, p.1 x, p.1 y)
  have inv : Involutive swap := by
    rintro ⟨f,u,v⟩
    simp only [swap, Prod.mk.injEq,update_of_ne ne,update_self,and_true]
    funext z
    by_cases a : z = x
    · subst z
      simp [update_of_ne ne]
    by_cases b : z = y
    · subst z
      simp
    simp [update_of_ne a,update_of_ne b]
  have e := Fintype.sum_bijective _ inv.bijective
    (fun p => g (p.1 x) (p.1 y)) (fun p => g p.2.1 p.2.2) (fun _ => rfl)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at e
  simpa only [sq, FieldSize, Fintype.card_prod,Nat.cast_mul] using e

/-- `lem:down` One representative from each class attains at least the normalized fractional clone score. -/
theorem project_plan [Nonempty Y] {w : Reward X} (z : ∀ x c, w x x c = 0)
    (t : Plan (X × Y)) :
    ∃ a : Plan X, score (liftWeight Y w) t ≤ FieldSize Y ^ 2 * score w a := by
  let a (f : X → Y) := t.pull (fun x => (x,f x))
  let g (x y : X) (u v : Y) := w x y (t.call (x,u) (y,v))
  have pair (x y) : FieldSize (X → Y) * (∑ u, ∑ v, g x y u v) =
      FieldSize Y ^ 2 * (∑ f : X → Y, g x y (f x) (f y)) := by
    by_cases ne : x = y
    · subst y
      simp [g,z]
    exact (clone_pair ne (g x y)).symm
  have avg : (∑ _ : X → Y, score (liftWeight Y w) t) =
      ∑ f : X → Y, FieldSize Y ^ 2 * score w (a f) := by
    rw [sum_const,card_univ,nsmul_eq_mul,clone_sum]
    change FieldSize (X → Y) * (∑ x, ∑ y, ∑ u, ∑ v, g x y u v) = _
    simp only [mul_sum,score,a,plan_pull]
    rw [sum_comm (s:=univ (α:=X → Y))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s:=univ (α:=X → Y))]
    refine sum_congr rfl fun y _ => ?_
    simpa only [mul_sum,g] using pair x y
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty avg.le
  exact ⟨a f,h⟩

end
end ThinBinets
