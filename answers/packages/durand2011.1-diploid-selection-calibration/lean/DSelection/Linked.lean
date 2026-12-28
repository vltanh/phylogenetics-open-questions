module

public import DSelection.LinkedDefs
public import DSelection.Small

@[expose] public section
namespace DSelection
open Finset

lemma breeding_lower (x : Fin 3 → Bool) : -24/10 ≤ breeding x := by
  unfold breeding
  split_ifs <;> norm_num

theorem viability_positive (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (x y : Fin 3 → Bool) :
    0 < viability e x y := by
  unfold viability
  linarith [mul_le_mul_of_nonneg_left (breeding_lower x) lo,
    mul_le_mul_of_nonneg_left (breeding_lower y) lo]

theorem viability_increasing (e : ℝ) (lo : 0 < e) (x x' y : Fin 3 → Bool)
    (inc : alleleOrder x x') (ne : x ≠ x') :
    viability e x y < viability e x' y := by
  have strict : breeding x < breeding x' := by
    by_cases h0 : x 0 ≠ x' 0
    · have a := inc 0
      have b := inc 1
      have c := inc 2
      unfold breeding
      split_ifs <;> simp_all <;> norm_num
    push Not at h0
    by_cases h1 : x 1 ≠ x' 1
    · have b := inc 1
      have c := inc 2
      unfold breeding
      rw [h0]
      split_ifs <;> simp_all <;> norm_num
    push Not at h1
    have h2 : x 2 ≠ x' 2 := by
      intro eq
      exact ne (funext fun i => by fin_cases i <;> assumption)
    have c := inc 2
    unfold breeding
    rw [h0,h1]
    split_ifs <;> simp_all <;> norm_num
  unfold viability
  linarith [mul_lt_mul_of_pos_left strict lo]

theorem linked_law (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) :
    Law linkedBase ∧ Law (linkedLaw e) ∧
    diploidMarginal linkedBase (linkedViability e) = linkedLaw e ∧
    reweight linkedBase (linkedFitness e) = linkedLaw e := by
  have hp : Law linkedBase := by
    constructor
    · intro i
      unfold linkedBase
      split <;> norm_num
    · norm_num [Fin.sum_univ_succ,linkedBase]
  let u (i) := e * breeding (linkedGenome i)
  have h : avg linkedBase u = 0 := by
    norm_num [avg,u,Fin.sum_univ_succ,linkedBase,breeding,linkedGenome]
    ring
  have norm : avg linkedBase (linkedFitness e) = 1 := by
    unfold avg linkedFitness
    rw [show (fun i => linkedBase i * (1 + e * breeding (linkedGenome i))) =
      fun i => linkedBase i + linkedBase i * u i by funext i; unfold u; ring]
    rw [sum_add_distrib,hp.2,show (∑ i, linkedBase i * u i) = 0 from h,add_zero]
  have q : reweight linkedBase (linkedFitness e) = linkedLaw e := by
    funext i
    rw [reweight,norm,div_one]
    rfl
  refine ⟨hp,?_,(additive_viability linkedBase u hp h).trans q,q⟩
  rw [← q]
  refine reweight_law _ _ hp ?_ (by rw [norm];norm_num)
  intro i
  unfold linkedFitness
  linarith [mul_le_mul_of_nonneg_left (breeding_lower (linkedGenome i)) lo]

theorem linked_marginal (e : ℝ) (i : Fin 3) :
    avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0) -
      avg linkedBase (fun x => if linkedGenome x i then 1 else 0) =
      if i = 2 then 3*e/8 else e/16 := by
  fin_cases i <;> norm_num [avg,linkedLaw,linkedBase,linkedFitness,breeding,
    linkedGenome,Fin.sum_univ_succ] <;> ring


set_option maxHeartbeats 1600000 in
theorem linked_identities (e r : ℝ) :
    linkedPay e r (fun c => (c.1:ℝ) - c.2) = e * (1 + 3*r)/8 ∧
    linkedPay e r (fun c => (c.1:ℝ) + c.2) = (12 + 6*r + e*(1 - 3*r))/16 ∧
    linkedPay e r observed = (9-e)/16 ∧
    linkedPay e r ratioPayoff = e*(17*r-1)/64 := by
  simp only [linkedPay,paired,avg,patterns,tally,Fin.sum_univ_succ]
  norm_num [linkedLaw,linkedBase,linkedFitness,breeding,linkedGenome,linkedMask,observed,ratioPayoff]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem linked_response (e r : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    0 < linkedPay e r observed ∧
    linkedPopulation e r = 2*e*(1 + 3*r)/(12 + 6*r + e*(1-3*r)) ∧
    linkedMean e r = e*(17*r-1)/(4*(9-e)) := by
  obtain ⟨a,b,c,d⟩ := linked_identities e r
  have pos : 0 < 12 + 6*r + e*(1-3*r) := by nlinarith
  have h : 0 < 9-e := by linarith
  refine ⟨by rw [c]; positivity,?_,?_⟩
  · rw [linkedPopulation,a,b]
    field_simp
    ring
  · rw [linkedMean,c,d]
    field_simp
    ring

theorem linked_reversal (e r : ℝ) (lo : 0 < e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    (∀ i, avg linkedBase (fun x => if linkedGenome x i then 1 else 0) <
      avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0)) ∧
    linkedPopulation 0 r = 0 ∧ linkedMean 0 r = 0 ∧ 0 < linkedPopulation e r ∧
    (linkedMean e r < 0 ↔ r < 1/17) := by
  obtain ⟨_,a,b⟩ := linked_response e r lo.le hi r0 r1
  obtain ⟨_,c,d⟩ := linked_response 0 r le_rfl (by norm_num) r0 r1
  rw [a,b,c,d]
  have pos : 0 < 12 + 6*r + e*(1-3*r) := by nlinarith
  refine ⟨?_,by simp,by simp,by positivity,?_⟩
  · intro i
    rw [← sub_pos,linked_marginal]
    split <;> positivity
  · rw [div_lt_iff₀ (show 0 < 4*(9-e) by linarith),zero_mul]
    constructor
    · intro h
      have := neg_of_mul_neg_right h lo.le
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg lo (by linarith)

end DSelection
