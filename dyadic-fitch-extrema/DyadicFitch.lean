module
public import CappedProfiles
public import TwoTips
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles Finset

def x (t : Shape) := cap 2 t 0
def y (t : Shape) := cap 2 t 1

theorem y_le_x (t : Shape) : y t≤x t := cap_antitone 2 t (show (0:Fin 2)≤1 by decide)

theorem tip_xy : x .tip=1 ∧ y .tip=1 := ⟨cap_tip ..,cap_tip ..⟩

theorem x_fork (l r:Shape) : x (.fork l r)=min (x l+y r) (y l+x r) := by
  have h:=congrFun (cap_fork 2 l r) 0
  change x (.fork l r)=_ at h
  apply le_antisymm
  · exact le_min (cap_both 2 l r 0 0 1 (by decide)) (cap_both 2 l r 0 1 0 (by decide))
  · rw [h];apply le_min';intro z hz
    rcases mem_union.mp hz with single|both
    · rcases mem_union.mp single with left|right
      all_goals obtain ⟨j,hj,rfl⟩:=mem_image.mp ‹_›;have := (mem_filter.mp hj).2;omega
    · obtain ⟨⟨i,j⟩,inside,rfl⟩:=mem_image.mp both
      have ij:=(mem_filter.mp inside).2
      change i.val+1+(j.val+1)≤3 at ij
      fin_cases i <;> fin_cases j
      · exact (min_le_left ..).trans (Nat.add_le_add_left (y_le_x r) _)
      · exact min_le_left ..
      · exact min_le_right ..
      · norm_num at ij


theorem y_fork (l r:Shape) : y (.fork l r)=min (min (x l) (x r)) (y l+y r) := by
  have h:=congrFun (cap_fork 2 l r) 1
  change y (.fork l r)=_ at h
  apply le_antisymm
  · exact le_min (le_min (cap_unary_left 2 l r 1 0 rfl) (cap_unary_right 2 l r 1 0 rfl)) (cap_both 2 l r 1 1 1 (by decide))
  · rw [h];apply le_min';intro z hz
    rcases mem_union.mp hz with single|both
    · rcases mem_union.mp single with left|right
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp left
        have eq:j=0:=Fin.ext (by have hh:=(mem_filter.mp hj).2;change j.val+1=1 at hh;omega)
        subst j;exact (min_le_left ..).trans (min_le_left ..)
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp right
        have eq:j=0:=Fin.ext (by have hh:=(mem_filter.mp hj).2;change j.val+1=1 at hh;omega)
        subst j;exact (min_le_left ..).trans (min_le_right ..)
    · obtain ⟨⟨i,j⟩,_,rfl⟩:=mem_image.mp both
      exact (min_le_right ..).trans (Nat.add_le_add
        (cap_antitone 2 l (show i≤1 by fin_cases i <;> decide))
        (cap_antitone 2 r (show j≤1 by fin_cases j <;> decide)))

theorem perfect_xy (j:ℕ) : x (perfect j)=Nat.fib (j+2) ∧ y (perfect j)=Nat.fib (j+1) := by
  induction j with
  | zero => exact tip_xy
  | succ j ih =>
    simp only [perfect,x_fork,y_fork,ih.1,ih.2,min_self,add_comm (Nat.fib (j+1)) (Nat.fib (j+2))]
    constructor
    · exact (Nat.add_comm ..).trans (Nat.fib_add_two (n:=j+1)).symm
    · have le:Nat.fib j≤Nat.fib (j+1):=Nat.fib_le_fib_succ
      rw [min_eq_left (show Nat.fib (j+2)≤Nat.fib (j+1)+Nat.fib (j+1) by rw [Nat.fib_add_two];omega)]

private theorem first_lines (t:Shape) : x t≤leaves t ∧ x t+y t≤leaves t+1 := by
  refine ⟨cap_le_leaves 2 t 0,?_⟩
  induction t with
  | tip => decide
  | fork l r il ir =>
    have xl:=cap_le_leaves 2 l 0
    have hx: x (.fork l r)≤x l+y r := by rw [x_fork];exact min_le_left ..
    have hy: y (.fork l r)≤x r := by rw [y_fork];omega
    change x l≤leaves l at xl
    simp only [leaves];omega

private theorem tip_line (j:ℕ) : 2^j*2 ≤ 2^j*Nat.fib (j+1)+Nat.fib (j+2) := by
  rcases j with _|j
  · decide
  rcases j with _|j
  · decide
  have big : 2≤Nat.fib (j+2+1) := by
    change Nat.fib 3≤_;exact Nat.fib_mono (by omega)
  exact (Nat.mul_le_mul_left (2^(j+2)) big).trans (Nat.le_add_right ..)

/-- All affine supporting lines hold simultaneously, even away from their
interpolation intervals. The second coordinate bounds the sum of both costs. -/
theorem supporting_lines (j:ℕ) (t:Shape) :
    2^j*x t ≤ 2^j*Nat.fib j+Nat.fib (j+1)*leaves t ∧
    2^j*(x t+y t) ≤ 2^j*Nat.fib (j+1)+Nat.fib (j+2)*leaves t := by
  induction j generalizing t with
  | zero => simpa [add_comm 1] using first_lines t
  | succ j ih =>
    cases t with
    | tip =>
      simp only [tip_xy.1,tip_xy.2,leaves,mul_one]
      refine ⟨?_,tip_line (j+1)⟩
      have b:1≤Nat.fib (j+1):=Nat.fib_pos.mpr (by omega)
      have := Nat.mul_le_mul_left (2^(j+1)) b;simp only [mul_one] at this;omega
    | fork l r =>
      obtain ⟨il,hl⟩:=ih l;obtain ⟨ir,hr⟩:=ih r
      let A:=2^j
      have bx : 2*x (.fork l r)≤(x l+y l)+(x r+y r) := by
        rw [x_fork];omega
      have by' : 2*y (.fork l r)≤x l+x r := by rw [y_fork];omega
      have sx:=Nat.add_le_add hl hr
      have hx:=Nat.mul_le_mul_left A bx
      have sy:=Nat.add_le_add il ir
      have hy:=Nat.mul_le_mul_left A by'
      dsimp [A] at hx hy
      simp only [leaves,pow_succ,Nat.mul_add] at hx hy ⊢
      constructor
      · nlinarith only [hx,sx]
      · change 2^j*2*x (.fork l r)+2^j*2*y (.fork l r) ≤
          2^j*2*Nat.fib (j+2)+(Nat.fib (j+3)*leaves l+Nat.fib (j+3)*leaves r)
        have f0 : Nat.fib (j+2)=Nat.fib j+Nat.fib (j+1) := Nat.fib_add_two
        have f1 : Nat.fib (j+3)=Nat.fib (j+1)+Nat.fib (j+2) := Nat.fib_add_two
        rw [f1,f0]
        rw [f0] at sx
        nlinarith only [hx,hy,sx,sy]

end FitchExtremum.Dyadic
