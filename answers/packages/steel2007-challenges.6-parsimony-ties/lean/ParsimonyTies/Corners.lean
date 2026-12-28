module
public import ParsimonyTies.Local
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

variable {I : Type} [Fintype I]

theorem boundary_gain (T : Graph n) (l : DataSet n r k → ℝ) (h : atBoundary T l)
    (Z : Rule n r k) (safe : ∀ p, legal r T p → 0 ≤ correct Z T p) :
    0 ≤ ∑ x, l x * Z x T := by
  let M := ∑ x, |Z x T|
  have m : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  by_contra! bad
  let ε := -(∑ x, l x * Z x T)/(M+1)
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (by linarith)
  obtain ⟨p,hp,ok⟩ := h ε ep
  have gap : correct Z T p - (∑ x, l x * Z x T) ≤ ε * M := by
    unfold correct M
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sub_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ok x) (abs_nonneg _))
  have eq : ε * (M+1) = -(∑ x, l x * Z x T) := div_mul_cancel₀ _ (by linarith)
  linarith [safe p hp]

theorem block_gain (tag : DataSet n r k → I) (Z : Rule n r k)
    (T : Graph n) (S : Finset I) (b : ℝ) (pos : 0 < b)
    (h : atBoundary T (fun y => if tag y ∈ S then b else 0))
    (safe : ∀ p, legal r T p → 0 ≤ correct Z T p) :
    0 ≤ ∑ i ∈ S, blockSum tag Z i T := by
  have e := boundary_gain T _ h Z safe
  rw [← sum_fiberwise univ tag] at e
  have eq : (∑ i, ∑ x ∈ univ.filter (fun y => tag y = i),
      (if tag x ∈ S then b else 0) * Z x T) = b * ∑ i ∈ S, blockSum tag Z i T := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∈ S) (by
      intro i _ hne
      by_contra bad
      apply hne
      exact sum_eq_zero fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_right bad,zero_mul])]
    rw [show univ.filter (fun i => i ∈ S) = S by ext; simp,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [blockSum,mul_sum]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_left hi]
  rw [eq] at e
  exact nonneg_of_mul_nonneg_right e pos

end ParsimonyTies
