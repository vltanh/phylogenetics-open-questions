module
public import Extremum

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles

/-- On the smaller side of an interior dyadic knot the preceding affine
supporting line is strictly tighter. -/
private theorem strict_line (k:ℕ) (t:Shape) (small:leaves t<2^(k+2)) :
    2^(k+2)*(x t+y t) < 2^(k+2)*Nat.fib (k+3)+Nat.fib (k+4)*leaves t := by
  have bound:=(supporting_lines (k+1) t).2
  change 2^(k+1)*(x t+y t)≤2^(k+1)*Nat.fib (k+2)+Nat.fib (k+3)*leaves t at bound
  have gap:=Nat.mul_lt_mul_of_pos_left small (Nat.fib_pos.mpr (by omega : 0<k+1))
  have f1:Nat.fib (k+3)=Nat.fib (k+1)+Nat.fib (k+2):=Nat.fib_add_two
  have f2:Nat.fib (k+4)=Nat.fib (k+2)+Nat.fib (k+3):=Nat.fib_add_two
  rw [f2,f1]
  rw [f1] at bound
  rw [show 2^(k+2)=2^(k+1)*2 by rw [←pow_succ]] at gap ⊢
  nlinarith only [gap,bound]

private theorem large_child (k:ℕ) (l r:Shape) (size:leaves l+leaves r=2^(k+3))
    (attain:x (.fork l r)=Nat.fib (k+5)) : 2^(k+2)≤leaves l := by
  by_contra! sm
  have sl:=strict_line k l sm
  have br:=(supporting_lines (k+2) r).2
  change 2^(k+2)*(x r+y r)≤2^(k+2)*Nat.fib (k+3)+Nat.fib (k+4)*leaves r at br
  have xx:2*x (.fork l r)≤(x l+y l)+(x r+y r):=by rw [x_fork];omega
  rw [attain,show Nat.fib (k+5)=Nat.fib (k+3)+Nat.fib (k+4) from Nat.fib_add_two] at xx
  have eq:=congrArg (fun z=>Nat.fib (k+4)*z) size
  have ab:=Nat.mul_le_mul_left (2^(k+2)) xx
  change Nat.fib (k+4)*(leaves l+leaves r)=Nat.fib (k+4)*2^(k+3) at eq
  rw [show 2^(k+3)=2^(k+2)*2 by rw [←pow_succ]] at eq
  nlinarith only [sl,br,eq,ab]

private theorem one_tip (t:Shape) (sz:leaves t=1) : t=.tip := by
  cases t with
  | tip=>rfl
  | fork l r=>have:=leaves_pos l;have:=leaves_pos r;simp [leaves] at sz;omega

private theorem y_three (t:Shape) (sz:leaves t=3) : y t≤1 := by
  cases t with
  | tip=>exact tip_xy.2.le
  | fork l r=>have h:=y_fork_line 0 l r;rw [sz] at h;norm_num at h;omega

private theorem child_sizes (j:ℕ) (l r:Shape) (size:leaves l+leaves r=2^(j+1))
    (attain:x (.fork l r)=Nat.fib (j+3)) : leaves l=2^j ∧ leaves r=2^j := by
  have lp:=leaves_pos l;have rp:=leaves_pos r
  rcases j with _|j
  · norm_num at size ⊢;omega
  rcases j with _|k
  · norm_num at size attain ⊢
    by_cases a:leaves l=1
    · rw [one_tip l a,x_fork,tip_xy.1] at attain
      have h:=y_three r (by omega);omega
    have ln:2≤leaves l:=by omega
    by_cases b:leaves r=1
    · rw [one_tip r b,x_fork,tip_xy.1] at attain
      have h:=y_three l (by omega);omega
    omega
  · have a:=large_child k l r size attain
    have swap:x (.fork r l)=x (.fork l r):=by rw [x_fork,x_fork];omega
    have b:=large_child k r l ((Nat.add_comm _ _).trans size) (swap.trans attain)
    change leaves l+leaves r=2^(k+2)*2 at size
    change leaves l=2^(k+2) ∧ leaves r=2^(k+2)
    omega

/-- A perfect binary topology is the only shape that attains the maximal
singleton support at a power-of-two order. -/
theorem perfect_iff_maximal (j:ℕ) (t:Shape) (size:leaves t=2^j) :
    x t=Nat.fib (j+2) ↔ t=perfect j := by
  refine ⟨?_,fun eq=>eq ▸ (perfect_xy j).1⟩
  induction j generalizing t with
  | zero=>intro _;exact one_tip t size
  | succ j ih=>
    cases t with
    | tip=>
      change 1=2^j*2 at size
      have pos:0<2^j:=by positivity
      omega
    | fork l r=>
      intro attain
      obtain ⟨ls,rs⟩:=child_sizes j l r size attain
      have xx:2*x (.fork l r)≤(x l+y l)+(x r+y r):=by rw [x_fork];omega
      have a:=x_dyadic j l ls;have b:=x_dyadic j r rs
      have c:=y_dyadic j l ls;have d:=y_dyadic j r rs
      change x (.fork l r)=Nat.fib (j+3) at attain
      rw [attain,show Nat.fib (j+3)=Nat.fib (j+1)+Nat.fib (j+2) from Nat.fib_add_two] at xx
      exact congrArg₂ Shape.fork (ih l ls (by omega)) (ih r rs (by omega))

/-- The ordinary Fitch minimum on a topology equals the worst attainable
minimum precisely on the perfect shape, for every two-letter alphabet. -/
theorem literal_unique {α:Type*} [Fintype α] [DecidableEq α] (a:α) (hr:Fintype.card α=2)
    (j:ℕ) (t:Shape) (size:leaves t=2^j) :
    minimumSupport a t=extremum a (2^j) ↔ t=perfect j := by
  rw [binary_cost a hr,literal_extremum a hr]
  exact perfect_iff_maximal j t size

end FitchExtremum.Dyadic
