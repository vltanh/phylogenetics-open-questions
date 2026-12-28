module
public import FixedTaxonLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma continuous_polynomial {d : ℕ} (P : MvPolynomial (Fin d) ℚ) :
    Continuous (fun x : Parameters d => eval₂ (algebraMap ℚ ℝ) x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add f g hf hg => simp only [eval₂_add]; exact hf.add hg
  | mul_X f i hf => simp only [eval₂_mul, eval₂_X]; exact hf.mul (continuous_apply i)

lemma continuous_likelihood {d m : ℕ} (p : Factors d m) (c : Counts m) :
    Continuous (likelihood p c) := by
  exact continuous_finsetProd _ fun s _ => (continuous_polynomial (p s)).pow _

lemma likelihood_pos {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hp : ∀ s, 0 < probability p x s) :
    0 < likelihood p c x := by
  exact prod_pos fun s _ => pow_pos (hp s) _

lemma log_sum {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hp : ∀ s, 0 < probability p x s) :
    Real.log (likelihood p c x) = logLikelihood p c x := by
  unfold likelihood
  rw [Real.log_prod (fun s _ => (pow_pos (hp s) (c s)).ne')]
  simp only [Real.log_pow, logLikelihood]

lemma polynomial_derivative {d : ℕ} (P : MvPolynomial (Fin d) ℚ) (γ : ℝ → Parameters d)
    (v : Parameters d) (t : ℝ) (hγ : ∀ i, HasDerivAt (fun u => γ u i) (v i) t) :
    HasDerivAt (fun u => eval₂ (algebraMap ℚ ℝ) (γ u) P)
      (∑ i, v i * eval₂ (algebraMap ℚ ℝ) (γ t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C, pderiv_C, eval₂_zero, mul_zero, sum_const_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [eval₂_add, map_add, mul_add, sum_add_distrib]
    exact hf.fun_add hg
  | mul_X f j hf =>
    have h (i : Fin d) :
        eval₂ (algebraMap ℚ ℝ) (γ t) (pderiv i (X j)) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst i; simp
      · simp [pderiv_X_of_ne (Ne.symm h), h]
    simp only [eval₂_mul, eval₂_X, pderiv_mul, eval₂_add, mul_add, sum_add_distrib, h]
    convert hf.fun_mul (hγ j) using 1
    simp [sum_mul, ← mul_assoc]
    ring

lemma log_path_derivative {d m : ℕ} (p : Factors d m) (c : Counts m)
    (γ : ℝ → Parameters d) (v : Parameters d) (t : ℝ)
    (hγ : ∀ i, HasDerivAt (fun u => γ u i) (v i) t)
    (hp : ∀ s, 0 < probability p (γ t) s) :
    HasDerivAt (fun u => logLikelihood p c (γ u))
      ((∑ i, v i * cleared p c (γ t) i) / (∏ s, probability p (γ t) s)) t := by
  have h (s : Fin m) := ((polynomial_derivative (p s) γ v t hγ).log (hp s).ne').const_mul (c s : ℝ)
  have hsum := HasDerivAt.fun_sum (u := univ) (fun s _ => h s)
  unfold logLikelihood
  convert hsum using 1
  · rfl
  have hprod : 0 < ∏ s, probability p (γ t) s := prod_pos fun i _ => hp i
  rw [div_eq_iff hprod.ne']
  unfold cleared
  simp only [mul_sum, sum_mul, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (probability p (γ t)) (mem_univ s)]
  have hs : 0 < eval₂ (algebraMap ℚ ℝ) (γ t) (p s) := hp s
  unfold probability
  field_simp

/-- `lem:score` Cleared score in a single edge coordinate. -/
theorem cleared_log_derivative {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (i : Fin d) (positive : ∀ s, 0 < probability p x s) :
    HasDerivAt (fun t => logLikelihood p c (Function.update x i t))
      (cleared p c x i / (∏ s, probability p x s)) (x i) := by
  let v : Parameters d := fun j => if i = j then 1 else 0
  have hv (j) : HasDerivAt (fun t => Function.update x i t j) (v j) (x i) := by
    by_cases hij : i = j
    · subst j; simp only [Function.update_self, v, ite_true]; exact hasDerivAt_id _
    · simp only [Function.update_of_ne (Ne.symm hij), v, ite_eq_right hij]; exact hasDerivAt_const _ _
  simpa [v] using log_path_derivative p c (Function.update x i) v (x i) hv
    (by simpa using positive)

end FixedTaxonLikelihoodProof
