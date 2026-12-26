module
public import FixedTaxonLikelihood.ScoreDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma pderiv_degree {d : ℕ} (p : MvPolynomial (Fin d) ℚ) (i : Fin d) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  by_cases h0 : pderiv i p = 0
  · simp [h0]
  have h : (X i * pderiv i p).totalDegree ≤ p.totalDegree := by
    conv_lhs => rw [p.as_sum, map_sum, mul_sum]
    refine totalDegree_finsetSum_le fun s hs => ?_
    rw [X_mul_pderiv_monomial]
    exact (totalDegree_smul_le ..).trans ((totalDegree_monomial_le ..).trans (le_totalDegree hs))
  rw [totalDegree_mul_of_isDomain (X_ne_zero i) h0,totalDegree_X] at h
  omega

/-- `lem:score` The cleared score is polynomial, of degree independent of the data multiplicities. -/
theorem score_polynomial {d m : ℕ} (p : Factors d m) (c : Counts m)
    (i : Fin d) (D : ℕ) (hd : ∀ s, (p s).totalDegree ≤ D) :
    (∀ x, eval₂ (algebraMap ℚ ℝ) x (scorePoly p c i) = cleared p c x i) ∧
      (scorePoly p c i).totalDegree ≤ D * m - 1 := by
  constructor
  · intro x
    simp only [scorePoly,eval₂_sum,eval₂_mul,eval₂_natCast,eval₂_prod,cleared,probability,map_natCast]
  · refine totalDegree_finsetSum_le fun s _ => ?_
    have h : (∏ q ∈ univ.erase s, p q).totalDegree ≤ D * (m-1) := by
      refine (totalDegree_finsetProd ..).trans ?_
      exact (sum_le_sum (fun q (_ : q ∈ univ.erase s) => hd q)).trans
        (by simp [card_erase_of_mem, Nat.mul_comm])
    have h' : (C (c s : ℚ) * pderiv i (p s)).totalDegree ≤ D-1 := by
      refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C,zero_add]
      exact (pderiv_degree _ _).trans (Nat.sub_le_sub_right (hd s) 1)
    refine (totalDegree_mul ..).trans ((Nat.add_le_add h' h).trans ?_)
    have hm : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos s)
    rw [Nat.mul_sub_left_distrib,mul_one]
    by_cases hD : D = 0
    · simp [hD]
    have hm' := Nat.mul_le_mul_left D hm
    rw [mul_one] at hm'
    omega

end FixedTaxonLikelihoodProof
