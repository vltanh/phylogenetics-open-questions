module

public import Bicomb.ShapePrune

@[expose] public noncomputable section

namespace Bicomb.Lift

open scoped Classical
open GroupElimination (fac)

abbrev Direction := List (ℤ × Form)

def signed : Direction → Law
  | [] => fun _ _ => 0
  | (a,f) :: L => fun x t => a * f.count x t + signed L x t

def derivative (k : ℕ) : Direction → Law
  | [] => fun _ _ => 0
  | (a,f) :: L => fun x t => a * Form.eval (Form.prune k f) x t + derivative k L x t

theorem cut_signed (L : Direction) {x c : Labels} {t : Hierarchy}
    (hc : c.Nonempty) (ht : Binary x t) (hd : Disjoint x c) :
    cut (signed L) c x t = fac c.card * derivative c.card L x t := by
  induction L with
  | nil => simp [cut,signed,derivative]
  | cons item L ih =>
    obtain ⟨a,f⟩ := item
    rw [signed,cut_add (fun x t => (a:ℝ) * f.count x t) (signed L),cut_mul,
      Form.cut_count f hc ht hd,ih,derivative]
    ring

theorem signed_exch (L : Direction) : Exchangeable (signed L) := by
  induction L with
  | nil => exact fun _ _ _ _ => rfl
  | cons item L ih =>
    obtain ⟨a,f⟩ := item
    intro x hx t σ
    simp only [signed,f.exchangeable x hx,ih x hx]

theorem signed_vanishes (L : Direction) (x : Labels) (t : Hierarchy) (ht : ¬ Binary x t) :
    signed L x t = 0 := by
  induction L with
  | nil => rfl
  | cons item L ih =>
    obtain ⟨a,f⟩ := item
    simp only [signed,ih,f.count_zero ht,mul_zero,zero_add]

theorem signed_total (L : Direction) (x : Labels) (n : ℕ) (hn : x.card = n) :
    mass (signed L) x (fun _ => True) =
      (L.map (fun v => if v.2.size = n then (v.1 : ℝ) else 0)).sum * fac n := by
  rw [mass_as_sum (signed_vanishes L x)]
  simp only [Finset.filter_true_of_mem (s := trees x) (fun _ _ => trivial)]
  induction L with
  | nil => simp [signed]
  | cons item L ih =>
    obtain ⟨a,f⟩ := item
    rw [signed, Finset.sum_add_distrib,← Finset.mul_sum,ih,List.map_cons,List.sum_cons,
      add_mul]
    have h := f.total_count x
    unfold total at h
    rw [h,hn]
    by_cases e : f.size = n <;> simp [e,eq_comm (a := n)]

end Bicomb.Lift
