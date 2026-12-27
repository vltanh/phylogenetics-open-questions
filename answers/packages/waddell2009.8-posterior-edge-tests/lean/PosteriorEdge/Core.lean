import PosteriorEdge.Defs

namespace PosteriorEdge
open scoped BigOperators

theorem pattern_probability (r : Rates) (j : Fin 4) (o : Bool) :
    patternProbability r j o = denominator r j/8 := by
  fin_cases j <;> cases o <;>
    norm_num [patternProbability, latentWeight, denominator, sign, rep, spin] <;> ring

theorem complement_symmetry (r : Rates) (j : Fin 4) :
    patternProbability r j true = patternProbability r j false := by
  rw [pattern_probability, pattern_probability]

theorem denominator_sum (r : Rates) : (∑ j, denominator r j/4) = 1 := by
  simp [denominator, sign, rep, spin, Fin.sum_univ_succ]
  <;> ring

theorem denominator_products (r : Rates) (j : Fin 4) :
    denominator r j =
      ((1+r 0)*(1+r 1*sign j 1)*(1+r 2*sign j 2) +
       (1-r 0)*(1-r 1*sign j 1)*(1-r 2*sign j 2))/2 := by
  fin_cases j <;> norm_num [denominator, sign, rep, spin] <;> ring

theorem denominator_pos (r : Rates) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (j : Fin 4) : 0 < denominator r j := by
  rw [denominator_products]
  have h0p : 0 < 1+r 0 := by linarith [(hr 0).1]
  have h0m : 0 < 1-r 0 := by linarith [(hr 0).2]
  have hp (i : Fin 3) : 0 < 1 + r i * sign j i := by
    unfold sign
    cases rep j i <;> norm_num [spin] <;> linarith [(hr i).1, (hr i).2]
  have hm (i : Fin 3) : 0 < 1 - r i * sign j i := by
    unfold sign
    cases rep j i <;> norm_num [spin] <;> linarith [(hr i).1, (hr i).2]
  exact div_pos (add_pos (mul_pos (mul_pos h0p (hp 1)) (hp 2))
    (mul_pos (mul_pos h0m (hm 1)) (hm 2))) (by norm_num)

theorem posterior_root_formula (r : Rates) (j : Fin 4) (o : Bool)
    (hD : denominator r j ≠ 0) :
    (∑ h : Bool, spin h*latentWeight r j o h)/patternProbability r j o =
      spin o*rootMean r j := by
  rw [pattern_probability]
  unfold rootMean
  fin_cases j <;> cases o <;>
    norm_num [latentWeight, numerator, denominator, sign, rep, spin] at * <;>
    field_simp <;> ring

/-- The table entry is the actual Bayes posterior from the independent-edge model. -/
theorem posterior_cell_bayes (r : Rates) (j : Fin 4) (o : Bool)
    (i : Fin 3) (a b : Bool) (hD : denominator r j ≠ 0) :
    posteriorCell r j o i a b =
      if state j o i = b then latentWeight r j o a / patternProbability r j o else 0 := by
  rw [pattern_probability]
  fin_cases j <;> fin_cases i <;> cases o <;> cases a <;> cases b <;>
    norm_num [posteriorCell, state, rootMean, latentWeight, numerator,
      denominator, sign, rep, spin] at * <;>
    field_simp <;> ring

theorem even_edge_moment (r : Rates) (i : Fin 3)
    (hD : ∀ j, denominator r j ≠ 0) :
    (∑ j, denominator r j/4*rootMean r j*sign j i) = r i := by
  have h0 := hD 0; have h1 := hD 1; have h2 := hD 2; have h3 := hD 3
  fin_cases i <;>
    simp [rootMean, denominator, numerator, sign, rep, spin, Fin.sum_univ_succ] at * <;>
    field_simp <;> ring

set_option maxHeartbeats 3000000 in
theorem posterior_cell_expansion (r : Rates) (d : Vec4)
    (hD : ∀ j, denominator r j ≠ 0) (i : Fin 3) (a b : Bool) :
    observedCell r d i a b =
      (1 + spin a*posteriorMean r d + spin b*leafMean d i +
        spin a*spin b*r i)/4 := by
  have h0 := hD 0; have h1 := hD 1; have h2 := hD 2; have h3 := hD 3
  fin_cases i <;> cases a <;> cases b <;>
    simp [observedCell, fittedFrequency, posteriorCell, state, posteriorMean,
      leafMean, rootMean, denominator, numerator, sign, rep, spin, Fin.sum_univ_succ] at * <;>
    field_simp <;> ring

theorem pearson_reduction (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = reducedPearson r d := by
  have hD : ∀ j, denominator r j ≠ 0 := fun j => ne_of_gt (denominator_pos r hr j)
  have hp (i : Fin 3) : 1+r i ≠ 0 := by linarith [(hr i).1]
  have hm (i : Fin 3) : 1-r i ≠ 0 := by linarith [(hr i).2]
  unfold pearson reducedPearson
  apply Finset.sum_congr rfl
  intro i _
  simp only [posterior_cell_expansion r d hD]
  simp [expectedCell, spin]
  have hs : 1 - (r i)^2 ≠ 0 := by
    have hfactor : 1 - (r i)^2 = (1 + r i) * (1 - r i) := by ring
    rw [hfactor]
    exact mul_ne_zero (hp i) (hm i)
  field_simp [hp i, hm i, hs] <;> ring_nf
  field_simp [hm i] <;> ring

theorem cubic_coefficient_formula (r : Rates)
    (hD : ∀ j, denominator r j ≠ 0) :
    cubicCoefficient r =
      -2*r 0*r 1*r 2*(1-(r 0)^2)*(1-(r 1)^2)*(1-(r 2)^2) /
        (denominator r 0*denominator r 1*denominator r 2*denominator r 3) := by
  unfold cubicCoefficient rootMean
  field_simp [hD 0, hD 1, hD 2, hD 3]
  norm_num [denominator, numerator, sign, rep, spin]
  <;> ring

theorem cubic_coefficient_negative (r : Rates)
    (hr : ∀ i, 0 < r i ∧ r i < 1) : cubicCoefficient r < 0 := by
  rw [cubic_coefficient_formula r (fun j => ne_of_gt (denominator_pos r hr j))]
  have hs (i : Fin 3) : 0 < 1-(r i)^2 := by
    nlinarith [(hr i).1, (hr i).2]
  have hd : 0 < denominator r 0*denominator r 1*denominator r 2*denominator r 3 := by
    exact mul_pos (mul_pos (mul_pos (denominator_pos r hr 0)
      (denominator_pos r hr 1)) (denominator_pos r hr 2)) (denominator_pos r hr 3)
  apply div_neg_of_neg_of_pos _ hd
  have hprod : 0 < 2*r 0*r 1*r 2*(1-(r 0)^2)*(1-(r 1)^2)*(1-(r 2)^2) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (hr 0).1) (hr 1).1) (hr 2).1) (hs 0)) (hs 1)) (hs 2)
  nlinarith

theorem odd_map_kernel (r : Rates) (d : Vec4) (hb : cubicCoefficient r ≠ 0) :
    (posteriorMean r d = 0 ∧ ∀ i, leafMean d i = 0) ↔ ∀ j, d j = 0 := by
  constructor
  · rintro ⟨hm, hl⟩
    have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
    simp [leafMean, sign, rep, spin, Fin.sum_univ_succ] at h0 h1 h2
    have hd1 : d 1 = -d 0 := by linarith
    have hd2 : d 2 = -d 0 := by linarith
    have hd3 : d 3 = d 0 := by linarith
    have hm' : d 0*(4*cubicCoefficient r) = 0 := by
      simp [posteriorMean, Fin.sum_univ_succ, hd1, hd2, hd3] at hm
      unfold cubicCoefficient
      nlinarith [hm]
    have hd0 : d 0 = 0 := (mul_eq_zero.mp hm').resolve_right (mul_ne_zero (by norm_num) hb)
    intro j
    fin_cases j <;> simp_all
  · intro hd
    constructor
    · simp [posteriorMean, hd]
    · intro i; simp [leafMean, hd]

theorem binary_quadratic (r m b : ℝ) (hr : 1-r^2 ≠ 0) :
    (m^2+b^2-2*r*m*b)/(1-r^2) = (m-r*b)^2/(1-r^2)+b^2 := by
  field_simp [hr]
  <;> ring

theorem binary_quadratic_nonneg (r m b : ℝ) (hr : 0 < 1-r^2) :
    0 ≤ (m^2+b^2-2*r*m*b)/(1-r^2) := by
  rw [binary_quadratic r m b (ne_of_gt hr)]
  positivity

theorem binary_quadratic_zero (r m b : ℝ) (hr : 0 < 1-r^2) :
    (m^2+b^2-2*r*m*b)/(1-r^2) = 0 ↔ m = 0 ∧ b = 0 := by
  rw [binary_quadratic r m b (ne_of_gt hr)]
  constructor
  · intro h
    have hb : b^2 = 0 := by
      have : 0 ≤ (m-r*b)^2/(1-r^2) := by positivity
      nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    subst b
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    have hm2 : m^2 = 0 := ((div_eq_zero_iff).mp h).resolve_right (ne_of_gt hr)
    exact ⟨by nlinarith [sq_nonneg m], rfl⟩
  · rintro ⟨rfl,rfl⟩; simp

theorem pearson_zero_iff_antipodal (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = 0 ↔ ∀ j, d j = 0 := by
  rw [pearson_reduction r d hr]
  have hs (i : Fin 3) : 0 < 1-(r i)^2 := by nlinarith [(hr i).1,(hr i).2]
  have hn (i : Fin 3) : 0 ≤
      ((posteriorMean r d)^2+(leafMean d i)^2-
        2*r i*posteriorMean r d*leafMean d i)/(1-(r i)^2) :=
    binary_quadratic_nonneg _ _ _ (hs i)
  constructor
  · intro h
    have hz : ∀ i, ((posteriorMean r d)^2+(leafMean d i)^2-
        2*r i*posteriorMean r d*leafMean d i)/(1-(r i)^2) = 0 := by
      simpa only [Finset.mem_univ, forall_true_left] using
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h
    have hm := ((binary_quadratic_zero _ _ _ (hs 0)).mp (hz 0)).1
    have hl (i : Fin 3) := ((binary_quadratic_zero _ _ _ (hs i)).mp (hz i)).2
    exact (odd_map_kernel r d (ne_of_lt (cubic_coefficient_negative r hr))).mp ⟨hm,hl⟩
  · intro hd
    simp [reducedPearson, posteriorMean, leafMean, hd]

theorem half_posterior (j : Fin 4) :
    rootMean (fun _ => 1/2) j =
      (5*(sign j 0+sign j 1+sign j 2)-2*sign j 0*sign j 1*sign j 2)/14 := by
  fin_cases j <;> norm_num [rootMean, numerator, denominator, sign, rep, spin]

theorem half_pearson_matrix (d : Vec4) :
    pearson (fun _ => 1/2) d = quad4 halfPearson (walsh d) := by
  rw [pearson_reduction _ _ (by intro i; norm_num)]
  norm_num [reducedPearson, posteriorMean, leafMean, half_posterior, quad4,
    halfPearson, walsh, sign, rep, spin, Fin.sum_univ_succ]
  <;> ring

theorem half_covariance_entries (i k : Fin 4) :
    (∑ j : Fin 4, denominator (fun _ => 1/2) j/4 *
      (walsh (fun z => if z = j then 1 else 0) i) *
      (walsh (fun z => if z = j then 1 else 0) k)) = halfCov i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [denominator, sign, rep, spin, walsh, halfCov, Fin.sum_univ_succ]

theorem half_trace : Matrix.trace (halfPearson * halfCov) = 57/14 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, halfPearson, halfCov,
    Fin.sum_univ_succ]

theorem half_second_trace :
    2*Matrix.trace ((halfPearson*halfCov)*(halfPearson*halfCov)) = 1191/98 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, halfPearson, halfCov,
    Fin.sum_univ_succ]

theorem half_moment_mismatch :
    2*Matrix.trace ((halfPearson*halfCov)*(halfPearson*halfCov)) ≠
      2*Matrix.trace (halfPearson*halfCov) := by
  rw [half_second_trace, half_trace]
  norm_num

theorem half_cov_inverse : halfCov*halfCovInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, halfCov, halfCovInv, Fin.sum_univ_succ]

theorem half_whitening (d : Vec4) :
    quad4 halfCovInv (walsh d) =
      16/7*(d 0)^2 + 16/3*((d 1)^2+(d 2)^2+(d 3)^2) := by
  norm_num [quad4, halfCovInv, walsh, Fin.sum_univ_succ]
  <;> ring

end PosteriorEdge
