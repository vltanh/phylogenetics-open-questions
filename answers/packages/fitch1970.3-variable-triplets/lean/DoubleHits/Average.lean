module
public import DoubleHits.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {I S K : Type} [Fintype I] [Fintype S] [Fintype K]

theorem avg_const (w : I → ℝ) (hw : law w) (c : ℝ) : avg w (fun _ => c) = c := by
  rw [avg,← sum_mul,hw.2,one_mul]

theorem avg_add (w f g : I → ℝ) : avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_scale (w f : I → ℝ) (c : ℝ) : avg w (fun i => c * f i) = c * avg w f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_sum (w : I → ℝ) (f : I → K → ℝ) :
    avg w (fun i => ∑ j, f i j) = ∑ j, avg w (fun i => f i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_bool (w : S → ℝ) (v : S → Bool) (a : ℝ) (hw : law w)
    (ha : (∑ s, if v s then w s else 0) = a) (x y : ℝ) :
    avg w (fun s => if v s then x else y) = mix a x y := by
  have h (s : S) : w s * (if v s then x else y) =
      (if v s then w s else 0) * (x-y) + w s * y := by
    split <;> ring
  simp only [avg,h,sum_add_distrib,← sum_mul,ha,hw.2,mix]
  ring

theorem pick_one (w f : I → ℝ) (i : I) (c : ℝ) (hw : law w)
    (other : ∀ j, j ≠ i → f j = c) :
    avg w f = mix (w i) (f i) c := by
  have step (j : I) : w j * f j = (if j = i then w i * (f i - c) else 0) + w j * c := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      ring
    rw [ite_eq_right h,other j h,zero_add]
  simp only [avg,step,sum_add_distrib,← sum_mul,hw.2,mix]
  simp
  ring

theorem changed_law (k : H) : law (changed k) := by
  constructor
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [changed]
  · fin_cases k <;> norm_num [changed,Fin.sum_univ_succ]

theorem seen_law (k : H) : law (seen k) := by
  constructor
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [seen]
  · fin_cases k <;> norm_num [seen,Fin.sum_univ_succ]

end DoubleHits
