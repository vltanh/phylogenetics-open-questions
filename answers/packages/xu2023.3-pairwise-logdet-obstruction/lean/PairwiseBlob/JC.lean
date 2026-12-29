module

public import PairwiseBlob.JCDefs

@[expose] public section

namespace PairwiseBlob

theorem transition_mul (x y : ℝ) : transition x * transition y = transition (x*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, transition, jcPair] <;> ring

theorem path_transition (w : Parameters) (p : List (Fin 9)) :
    (p.map fun e => transition (w e)).prod = transition (pathProduct w p) := by
  induction p with
  | nil =>
    ext i j
    simp [pathProduct, transition, jcPair, Matrix.one_apply]
    split <;> norm_num
  | cons e p ih =>
    rw [List.map_cons, List.prod_cons, ih, transition_mul]
    rfl

theorem pair_along_path (w : Parameters) (p : List (Fin 9)) (i j : Base) :
    (1/4 : ℝ) * ((p.map fun e => transition (w e)).prod i j) =
      jcPair (pathProduct w p) i j := by
  rw [path_transition]
  simp only [transition, Matrix.of_apply]
  ring

theorem pair_mixture (w : Parameters) (γ : ℝ) (l r : Fin 6 → List (Fin 9))
    (p : Fin 6) (i j : Base) :
    γ * jcPair (pathProduct w (l p)) i j + (1-γ)*jcPair (pathProduct w (r p)) i j =
      jcPair (pathKernel w γ l r p) i j := by
  simp only [jcPair, pathKernel]
  split <;> ring

theorem pair_marginals (z : ℝ) (i : Base) :
    (∑ j, jcPair z i j) = 1/4 ∧ (∑ j, jcPair z j i) = 1/4 := by
  constructor <;> fin_cases i <;> norm_num [Fin.sum_univ_succ, jcPair] <;> ring

theorem pair_determinant (z : ℝ) :
    (Matrix.of (jcPair z)).det = z^3 / 256 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, jcPair]
  ring

theorem logdet_formula (z : ℝ) :
    normalized (Matrix.of (jcPair z)) = logDet z := by
  unfold normalized logDet
  rw [pair_determinant]
  simp only [Matrix.of_apply, (pair_marginals z _).1, (pair_marginals z _).2,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : Real.sqrt (((1 / 4 : ℝ)^4) * ((1 / 4 : ℝ)^4)) = 1/256 := by
    rw [Real.sqrt_mul_self (by positivity)]
    norm_num
  rw [hs, div_div_eq_mul_div, show z^3 / 256 * 256 / 1 = z^3 by ring, Real.log_pow]
  norm_num
  ring

theorem jc_increments (z : ℝ) (i j : Base) :
    transition z i (klein i j) = transition z 0 j ∧
    chi (klein i j) = chi i * chi j ∧ klein i (klein i j) = j := by
  fin_cases i <;> fin_cases j <;> norm_num [transition, jcPair, klein, chi]

private theorem chi_power (j : Base) (n : ℕ) :
    (chi j)^n = if n % 2 = 1 then chi j else 1 := by
  have hs : (chi j)^2 = 1 := by fin_cases j <;> norm_num [chi]
  calc
    (chi j)^n = (chi j)^(n % 2 + 2 * (n/2)) := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [pow_add, pow_mul, hs, one_pow, mul_one]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem edge_moment (z : ℝ) (n : ℕ) :
    (∑ j, transition z 0 j * (chi j)^n) = if n % 2 = 1 then z else 1 := by
  simp only [chi_power]
  split <;> norm_num [Fin.sum_univ_succ, transition, jcPair, chi] <;> ring

private theorem site_product (r : Base) (X : Fin 9 → Base) (p : List (Fin 9)) :
    chi (site r X p) = chi r * ∏ e, (chi (X e))^(p.count e) := by
  induction p generalizing r with
  | nil => simp [site]
  | cons e p ih =>
    change chi (site (klein r (X e)) X p) = _
    rw [ih, (jc_increments 1 r (X e)).2.1]
    have hp : (∏ i, chi (X i) ^ ((e :: p).count i)) =
        (∏ i, chi (X i) ^ (p.count i)) * chi (X e) := by
      have he (i) : chi (X i)^((e :: p).count i) =
          chi (X i)^(p.count i) * if e = i then chi (X i) else 1 := by
        by_cases h : e = i <;> simp [h, pow_succ]
      simp only [he, Finset.prod_mul_distrib, Finset.prod_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hp]
    ring

private theorem four_sites (r : Base) (X : Fin 9 → Base) (paths : Fin 4 → List (Fin 9)) :
    (∏ i, chi (site r X (paths i))) =
      ∏ e, chi (X e)^(∑ i, (paths i).count e) := by
  have hr : (chi r)^4 = 1 := by fin_cases r <;> norm_num [chi]
  simp only [site_product, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hr, one_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem parity_expectation (w : Parameters) (paths : Fin 4 → List (Fin 9)) (r : Base) :
    fourthExpectation w paths r = parityProduct w paths := by
  unfold fourthExpectation parityProduct
  simp only [four_sites, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e j =>
    transition (w e) 0 j * chi j^(∑ i, (paths i).count e))]
  simp only [edge_moment]

end PairwiseBlob
