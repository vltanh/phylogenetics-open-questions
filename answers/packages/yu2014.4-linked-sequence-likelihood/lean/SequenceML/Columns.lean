module

public import SequenceML.Profile

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


lemma profile_apply (r : Alignment n s) (b : Block n) : profile r b = degree r b := rfl

lemma profile_column (r : Alignment n s) :
    profile r = ∑ j, unitMode (column r j) := by
  ext b
  rw [profile_apply,Finsupp.finsetSum_apply]
  unfold degree mismatch freq
  refine sum_congr rfl fun j _ => ?_
  change (if _ then 0 else 1 : ℕ) = if ∑ i, b i • (r i j) = 0 then 0 else 1
  simp [Finset.sum_apply]

lemma weight_column (x r : Alignment n s) : linearWeight x r =
    ∏ j, unitWeight (column x j) (column r j) := by
  by_cases h : ∑ i, r i = 0
  · have k (j : Fin s) : ∑ i, r i j = 0 := by
      simpa [Finset.sum_apply] using congrFun h j
    simp only [linearWeight,h,ite_true,phase,chars,unitWeight,column,k,prod_div_distrib,
      prod_const,card_univ,Fintype.card_fin]
    rw [prod_comm,pow_right_comm]
  rw [linearWeight,ite_eq_right h]
  simp only [funext_iff,Pi.zero_apply,Finset.sum_apply] at h
  push Not at h
  obtain ⟨j,g⟩ := h
  symm
  exact prod_eq_zero (mem_univ j) (by simp [unitWeight,column,g])

lemma mono_prod {ι : Type} (a : ι → Mode n) (b : ι → ℚ) (S : Finset ι) :
    ∏ j ∈ S, MvPolynomial.monomial (a j) (b j) =
      MvPolynomial.monomial (∑ j ∈ S, a j) (∏ j ∈ S, b j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S e h => simp [e,h]

/-- `lem:columns` Multiplication of single-site polynomials groups joint amplitudes by total clade degrees. -/
theorem Proof.column_product {n s : ℕ} (x : Alignment n s) (m : Mode n) :
    (profiles x).coeff m =
      ∑ r : Alignment n s, if profile r = m then linearWeight x r else 0 := by
  have h : profiles x = ∑ r : Alignment n s, MvPolynomial.monomial (profile r) (linearWeight x r) := by
    unfold profiles columnPoly
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin s) (_ : Fin n) => Base) _ _ (fun r => ?_)
    rw [profile_column,weight_column]
    exact mono_prod _ _ _
  rw [h,MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial]

end
end SequenceML
