module
public import FixedTaxonLikelihood.Model

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `lem:pack` Suppressing a path of length two multiplies its attenuations. -/
theorem channel_compose {r : ℕ} (hr : 2 ≤ r) (x y : ℝ) (i j : Fin r) :
    ∑ k : Fin r, ((1-x)/(r:ℝ) + if i = k then x else 0) *
      ((1-y)/(r:ℝ) + if k = j then y else 0) =
      (1-x*y)/(r:ℝ) + if i = j then x*y else 0 := by
  have h : 0 < (r:ℝ) := by positivity
  simp only [mul_add,add_mul,ite_mul,mul_ite,mul_zero,zero_mul,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
  split <;> field_simp <;> ring

end FixedTaxonLikelihoodProof
