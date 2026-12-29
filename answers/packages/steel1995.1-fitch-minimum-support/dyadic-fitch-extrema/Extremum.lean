module
public import DyadicFitch

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles Finset

theorem x_dyadic (j:ℕ) (t:Shape) (size:leaves t=2^j) : x t≤Nat.fib (j+2) := by
  have h:=(supporting_lines j t).1
  rw [size] at h
  exact Nat.le_of_mul_le_mul_left (show 2^j*x t≤2^j*Nat.fib (j+2) by
    rw [Nat.fib_add_two, Nat.mul_add, Nat.mul_comm (2^j) (Nat.fib (j+1))];exact h) (by positivity)

theorem y_fork_line (j:ℕ) (l r:Shape) :
    2^(j+1)*y (.fork l r) ≤ 2^(j+1)*Nat.fib j+Nat.fib (j+1)*leaves (.fork l r) := by
  have h:2*y (.fork l r)≤x l+x r := by rw [y_fork];omega
  have q:=Nat.mul_le_mul_left (2^j) h
  have b:=Nat.add_le_add (supporting_lines j l).1 (supporting_lines j r).1
  simp only [leaves,pow_succ,Nat.mul_add] at q ⊢
  nlinarith only [q,b]

theorem y_dyadic (j:ℕ) (t:Shape) (size:leaves t=2^j) : y t≤Nat.fib (j+1) := by
  cases t with
  | tip => rw [tip_xy.2];exact Nat.fib_pos.mpr (by omega)
  | fork l r =>
    cases j with
    | zero => have:=leaves_pos l;have:=leaves_pos r;simp [leaves] at size;omega
    | succ j =>
      have h:=y_fork_line j l r
      rw [size] at h
      exact Nat.le_of_mul_le_mul_left (show 2^(j+1)*y (.fork l r)≤2^(j+1)*Nat.fib (j+2) by
        rw [Nat.fib_add_two,Nat.mul_add,Nat.mul_comm (2^(j+1)) (Nat.fib (j+1))];exact h) (by positivity)

variable {α:Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem binary_cost (a:α) (hr:Fintype.card α=2) (t:Shape) : minimumSupport a t=x t := by
  have cast (k:ℕ) (hk:k=2) (i:Fin k) (zero:i.val=0) : cap k t i=x t := by
    subst k
    have eq:i=0:=Fin.ext zero
    rw [eq];rfl
  exact (cap_first a t).symm.trans (cast _ hr (first a) rfl)

theorem literal_extremum (a:α) (hr:Fintype.card α=2) (j:ℕ) :
    extremum a (2^j)=Nat.fib (j+2) := by
  obtain ⟨every,t,size,_,worst⟩:=sharp_extremum a (2^j) (by positivity)
  obtain ⟨c,msg,opt⟩:=minimum_attained a t
  have ub:=(worst c msg).trans (opt.le.trans ((binary_cost a hr t).le.trans (x_dyadic j t size)))
  obtain ⟨w,wmsg,wcount⟩:=every (perfect j) (leaves_perfect j)
  have lb:=(minimum_le a _ w wmsg).trans wcount
  rw [binary_cost a hr,(perfect_xy j).1] at lb
  exact le_antisymm ub lb

end FitchExtremum.Dyadic
