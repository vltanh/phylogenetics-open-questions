module
public import ShortTBR.Route
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {u P : ℝ} {r : Route} {c : Cut}
variable {α β : Type}

theorem E_sub (xs : Law α) (f g : α → ℝ) :
    E xs (fun x => f x-g x) = E xs f-E xs g := by
  simp only [show ∀ x y : ℝ, x-y=x+(-1)*y by intros; ring,E_add,E_mul]

theorem E_scale (xs : Law α) (f : α → ℝ) (t : ℝ) :
    E xs (fun x => f x*t) = E xs f*t := by
  rw [mul_comm _ t,← E_mul]; simp [mul_comm]

theorem pos_draw (hu : 0 < u) (hp : P ≤ 1/2) (v : r.valid u P)
    (b : Bool) (a : Fitch) : Positive (draw r b a) := by
  induction r generalizing b a with
  | tip => intro f h; simpa [draw,E] using h (single b,single b)
  | pair t s =>
    rw [draw]
    exact (pos_outcome (weaken v.1 hu.le hp) b).bind fun y =>
      (pos_outcome (weaken v.2 hu.le hp) b).map (fun w => (combine y w,combine (combine a y) w))
  | step t q w ih =>
    obtain ⟨f,l,h,_,g⟩ := v
    rw [draw]
    exact (pos_outcome (weaken f hu.le hp) b).bind fun y =>
      (pos_flip (hu.le.trans l) (h.trans hp) b).bind fun d =>
        (ih g d (combine a y)).map (fun z => (combine y z.1,z.2))

theorem pos_joint (hu : 0 < u) (hp : P ≤ 1/2) (v : c.valid u P)
    (b : Bool) : Positive (joint c b) :=
  (pos_draw hu hp v.2.2.1 false .both).bind fun y =>
    (pos_draw hu hp v.2.2.2.1 b .both).map fun z => (y,z)

theorem E_joint (c : Cut) (b : Bool) (f : Both × Both → ℝ) :
    E (joint c b) f =
    E (draw c.left false .both) fun a => E (draw c.right b .both) fun z => f (a,z) := by
  rw [joint,E_bind]
  congr 1
  funext a
  exact E_map _ (fun z => (a,z)) _

theorem E_scores (c : Cut) (f : ℝ → ℝ) :
    E (scores c) f = (E (joint c false) fun z => f (change z.1 z.2))*(1-c.q) +
      (E (joint c true) fun z => f (change z.1 z.2))*c.q := by
  simp only [scores,E_bind,E_flip,E_map _ (fun z : Both × Both => change z.1 z.2),Bool.not_false]

theorem joint_prod (c : Cut) (b : Bool) (f g : Both → ℝ) :
    E (joint c b) (fun z => f z.1*g z.2) =
    E (draw c.left false .both) f * E (draw c.right b .both) g := by
  rw [E_joint]
  simp only [E_mul,E_scale]

theorem unfold_original (v : Route) (b : Bool) (acc : Fitch) (p : ℝ) (f : Fitch → ℝ) :
    E (flip p b) (fun z => E (draw v z acc) fun k => f k.1) =
    E (outcome (v.original p) b) f := by
  induction v generalizing p b acc f with
  | tip => simp [Route.original,outcome,draw,E,Function.comp_def]
  | pair t s =>
    simp only [Route.original,draw,outcome,E_bind,E_map _ (combine _)]
    congr 1
    funext z
    congr 1
    funext y
    exact E_map _ (fun w => (combine y w,combine (combine acc y) w)) _
  | step t q v ih =>
    simp only [Route.original,draw,outcome,E_bind,E_map _ (combine _)]
    congr 1
    funext z
    congr 1
    funext y
    rw [← ih z (combine acc y) q (fun w => f (combine y w))]
    congr 1
    funext r
    exact E_map _ (fun w : Both => (combine y w.1,w.2)) _

theorem original_law (v : Route) (b : Bool) (acc : Fitch) (f : Fitch → ℝ) :
    E (draw v b acc) (fun k => f k.1) = E (outcome (v.original 0) b) f := by
  simpa [E_flip] using unfold_original v b acc 0 f

theorem draw_const (v : Route) (b : Bool) (acc : Fitch) (p : ℝ) :
    E (draw v b acc) (fun _ => p) = p := by
  rw [original_law _ _ _ (fun _ => p),E_out]
  unfold correct present
  ring

theorem joint_const (c : Cut) (b : Bool) (p : ℝ) :
    E (joint c b) (fun _ => p) = p := by
  simp only [E_joint,draw_const]

theorem scores_const (c : Cut) (p : ℝ) :
    E (scores c) (fun _ => p) = p := by
  rw [E_scores,joint_const,joint_const];ring

end ShortTBR
