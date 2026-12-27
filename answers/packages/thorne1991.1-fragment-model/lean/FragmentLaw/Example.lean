module
public import FragmentLaw.Truncation
public import FragmentLaw.Binary
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

theorem spectrum (i j : Fin 4) :
    (rates * modes) i j = modes i j * eig j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rates,modes,eig,Matrix.mul_apply,Fin.sum_univ_succ]

theorem inverse (i j : Fin 4) :
    (∑ k, modes i k * modes j k / norms k) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [modes,norms,Fin.sum_univ_succ]

theorem context : rates 0 1 = 2 ∧ rates 2 3 = 5 ∧ rates 0 1 ≠ rates 2 3 := by
  norm_num [rates]

end FragmentLaw
