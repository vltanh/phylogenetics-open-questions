module
public import FastMulRFSCritical.Classification
public import FastMulRFSCritical.Sparse
public import FastMulRFSCritical.FiveDrift
public import FastMulRFSCritical.Five
public import FastMulRFSCritical.Drift
public import FastMulRFSCritical.Ranked

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

theorem sparseBound {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (f : Ω → ℝ) (d : Slice Ω) (scale mass hitR hitT tailMass error : ℝ)
    (h : SparseLaw μ f d scale mass hitR hitT tailMass error) :
    scale * (mass * (hitR - hitT) - tailMass - 2*error) ≤ avg μ f := by
  have hp (x : Ω) : d.partialGap x + ind (d.rivalHit x) - ind (d.trueHit x) -
      ind (d.tail x) - ind (d.fault x)*2 ≤ f x := by
    by_cases ha : d.fault x
    · rw [show ind (d.fault x) = 1 by simp [ind,ha]]
      linarith [h.strata x, h.actual x, h.ideal x]
    rw [show ind (d.fault x) = 0 by simp [ind,ha], zero_mul, sub_zero, h.coupling x ha]
    exact h.strata x
  have e := LL.avg_mono μ hp
  have a (f g : Ω → ℝ) : avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
    simp only [avg, mul_add, Finset.sum_add_distrib]
  rw [LL.avg_sub, LL.avg_sub, LL.avg_sub, a, LL.avg_scale, h.cancel, h.rival, h.truth] at e
  linarith [h.high, h.bad]

theorem fiveGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (Five.retention C)
    let z := geometricRatio (C^5) (Five.retention C)
    SparseLaw μ f d a
      (t*(1-z)*z^3*((Nat.factorial 4 : ℝ)/4^4))
      ((Five.splitCount {{0,1},{2,3,4}} : ℝ)/Five.yuleFour.length)
      ((Five.splitCount {{0,4},{1,2,3}} : ℝ)/Five.yuleFour.length)
      (t*z^4) (9/C^20 + 6*(pendantSurvival C)^2) →
    a * (1/(20*C^9)) < avg μ f := by
  intro t z h
  apply lt_of_lt_of_le _ (sparseBound μ f d _ _ _ _ _ _ h)
  apply mul_lt_mul_of_pos_left _ ha
  convert Five.score_lower C hC using 1
  obtain ⟨hl,hb,hs,_⟩ := Five.yule_four_counts
  norm_num [Five.drift,hl,hb,hs,t,z]
  ring

theorem sevenGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    SparseLaw μ f d a
      (t*(1-z)*z^5*((Nat.factorial 6 : ℝ)/6^6))
      ((sixCount splitTwo false : ℝ)/yuleSix.length)
      ((sixCount splitThree false : ℝ)/yuleSix.length)
      (t*z^6) (shortError C + 15*(pendantSurvival C)^2 + (2/C^6)*t*z^2) →
    a * (1/C^11) < avg μ f := by
  intro t z h
  apply lt_of_lt_of_le _ (sparseBound μ f d _ _ _ _ _ _ h)
  apply mul_lt_mul_of_pos_left _ ha
  convert expanded_score_lower C hC using 1
  obtain ⟨hl,hb,hs,_⟩ := yule_six_counts
  norm_num [expandedLower,hl,hb,hs,t,z]
  ring

theorem completeGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    SparseLaw μ f d a
      (t*(1-z)*z^5*((Nat.factorial 6 : ℝ)/6^6))
      ((sixCount cladeTwo true : ℝ)/yuleSix.length)
      ((sixCount cladeThree true : ℝ)/yuleSix.length)
      (t*z^6) (shortError C + 15*(pendantSurvival C)^6 * fifthMoment (C^5)) →
    a * (1/C^11) < avg μ f := by
  intro t z h
  apply lt_of_lt_of_le _ (sparseBound μ f d _ _ _ _ _ _ h)
  apply mul_lt_mul_of_pos_left _ ha
  convert complete_score_lower C hC using 1
  obtain ⟨hl,_,_,hb,hs⟩ := yule_six_counts
  norm_num [completeLower,hl,hb,hs,t,z]
  ring

end FastMulRFSCritical
