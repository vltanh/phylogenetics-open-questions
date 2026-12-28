module

public import ReticulationMoments.PairDefs

public import ReticulationMoments.Variation

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

lemma jc_rev (t : ℝ) (a b : Base) : jc t a b = jc t b a := by
  simp [jc,eq_comm]

lemma jc_sum (t : ℝ) (a : Base) : ∑ b, jc t a b = 1 := by
  simp [jc,sum_add_distrib,Base]
  ring

lemma jc_comp (t s : ℝ) (a b : Base) :
    (∑ c, jc t a c * jc s c b) = jc (t*s) a b := by
  simp [jc,add_mul,mul_add,sum_add_distrib,Base]
  split <;> ring

lemma transferred (x : Base × Base) : transfer true x = pairLaw (1/4) x := by
  simp only [transfer,ite_true,← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have h (a) : ∑ r, jc (1/2) r a = 1 := by
    simp_rw [jc_rev _ _ a]
    exact jc_sum _ _
  simp_rw [h,one_mul,jc_rev _ _ x.1]
  rw [jc_comp]
  unfold pairLaw
  norm_num
  ring

lemma vertical (x : Base × Base) : transfer false x = pairLaw (1/16) x := by
  simp only [transfer,Bool.false_eq_true,ite_false,jc_comp,← sum_mul,← mul_sum]
  simp_rw [jc_rev _ _ x.1]
  rw [jc_comp]
  unfold pairLaw
  norm_num
  ring

lemma transfer_tv : tv (transfer false) (transfer true) = 9/64 := by
  rw [funext vertical,funext transferred,tv,Fintype.sum_prod_type]
  norm_num [Base,Fin.sum_univ_succ,pairLaw,jc]

theorem pair_comparison (ν : ProbabilityMeasure Probability)
    (mean : marginalMoment ν 1 = 1/2) :
    (∀ x, transfer false x + marginalMoment ν 1 * (transfer true x - transfer false x) =
      pairLaw (5/32) x) ∧
    tv (fun x : (Base × Base) × (Base × Base) => twoSiteLaw ν transfer transfer x.1 x.2)
      (fun x => pairLaw (5/32) x.1 * pairLaw (5/32) x.2) =
      (81/2048) * (marginalMoment ν 2 - 1/4) := by
  have avg (x) : transfer false x + marginalMoment ν 1 * (transfer true x - transfer false x) =
      pairLaw (5/32) x := by
    rw [mean,vertical,transferred]
    unfold pairLaw jc
    split <;> ring
  refine ⟨avg,?_⟩
  have e := two_site_tv ν transfer transfer
  simp only [fixedTwoSiteLaw,avg,transfer_tv] at e
  rw [e,mean]
  ring

end

end ReticulationMoments.Proof
