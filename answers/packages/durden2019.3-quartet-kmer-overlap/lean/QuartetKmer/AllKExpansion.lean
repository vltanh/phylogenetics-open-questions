module

public import QuartetKmer.Defs

@[expose] public section

noncomputable section
open scoped BigOperators
namespace QuartetKmer

private theorem polynomial_sum_zero (k : ℕ) (c : ℕ → ℝ) (hk : 0 < k) :
    (∑ j ∈ Finset.range k, c j * (0 : ℝ)^j) = c 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

private theorem polynomial_sum_deriv_zero (k : ℕ) (c : ℕ → ℝ) (hk : 1 < k) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range k, c j * x^j) (c 1) 0 := by
  have hd : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range k, c j * x^j)
      (∑ j ∈ Finset.range k, c j * ((j : ℝ) * (0 : ℝ)^(j-1))) 0 := by
    exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j (0 : ℝ)).const_mul (c j))
  convert hd using 1
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | j
    · simp
    rcases j with _ | j
    · exact (hj rfl).elim
    · simp
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

theorem merCoefficient_zero (k : ℕ) : merCoefficient k 0 = 3*(k : ℝ) := by
  simp [merCoefficient, Nat.choose_one_right]
  ring

theorem merCoefficient_one (k : ℕ) :
    merCoefficient k 1 = (9/2 : ℝ)*(k : ℝ)*((k : ℝ)-1) := by
  simp only [merCoefficient, Nat.reduceAdd, Nat.cast_choose_two]
  ring

theorem merCoefficient_nonneg (k j : ℕ) : 0 ≤ merCoefficient k j := by
  unfold merCoefficient
  positivity

theorem slopeX_pos {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < slopeXAt s k x := by
  have hterm : ∀ j ∈ Finset.range k,
      0 ≤ (merCoefficient k j * (j+1 : ℝ) / (1+(j+1 : ℝ)*s)) * x^j := by
    intro j _
    exact mul_nonneg
      (div_nonneg (mul_nonneg (merCoefficient_nonneg k j) (by positivity))
        (by positivity)) (pow_nonneg hx j)
  have hle := Finset.single_le_sum hterm (Finset.mem_range.mpr hk)
  have hcast : (0 : ℝ) < k := by exact_mod_cast hk
  have hfirst : 0 < (merCoefficient k 0 * (0+1 : ℝ) / (1+(0+1 : ℝ)*s)) * x^0 := by
    rw [merCoefficient_zero]
    positivity
  simp only [Nat.cast_zero] at hle
  exact hfirst.trans_le hle


theorem population_tangent (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatioAt s k) (3*((k : ℝ)-1)*s/(1+2*s)^2) 0 := by
  let a := fun j : ℕ => merCoefficient k j * (j+1 : ℝ) / (1+(j+1 : ℝ)*s)
  let b := fun j : ℕ => -(merCoefficient k j * (j+1 : ℝ)) / (1+(j+1 : ℝ)*s)^2
  have hA : HasDerivAt (slopeXAt s k) (a 1) 0 :=
    polynomial_sum_deriv_zero k a (by omega)
  have hB : HasDerivAt (slopeSAt s k) (b 1) 0 :=
    polynomial_sum_deriv_zero k b (by omega)
  have eqA : slopeXAt s k 0 = a 0 := polynomial_sum_zero k a (by omega)
  have eqB : slopeSAt s k 0 = b 0 := polynomial_sum_zero k b (by omega)
  have hA0 : slopeXAt s k 0 ≠ 0 := (slopeX_pos hs (by omega : 0 < k) le_rfl).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold populationRatioAt
  convert hB.div hA hA0 using 1
  rw [eqA,eqB]
  norm_num [a,b,merCoefficient_one,merCoefficient_zero]
  field_simp
  ring

theorem population_tangent_pos (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 2 ≤ k) :
    0 < 3*((k : ℝ)-1)*s/(1+2*s)^2 := by
  have h : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have := sub_pos.mpr h
  positivity

theorem unit_slopes (k : ℕ) (x : ℝ) :
    slopeXAt 1 k x = slopeX k x ∧ slopeSAt 1 k x = slopeS k x := by
  have h (j : ℕ) : 1 + (j + 1 : ℝ) * 1 = j + 2 := by ring
  simp only [slopeXAt,slopeSAt,slopeX,slopeS,h,and_self]

theorem unit_ratio (k : ℕ) : populationRatioAt 1 k = populationRatio k := by
  funext x
  simp [populationRatioAt,populationRatio,(unit_slopes k x).1,(unit_slopes k x).2]

theorem populationRatio_hasDerivAt {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  have h := population_tangent 1 (by norm_num) k hk
  rw [unit_ratio] at h
  convert h using 1
  ring

theorem unit_jacobians (k : ℕ) (e : ℝ) :
    starPoint 1 e = starAt e ∧ merJacobian12At 1 k e = merJacobian12 k e ∧
    merJacobian14At 1 k e = merJacobian14 k e := by
  have h : observationScaleAt 1 k e = observationScale k e := by
    unfold observationScaleAt observationScale
    simp_rw [fun x => (unit_slopes k x).1]
  have hv : populationVectorAt 1 k e = populationVector k e := by
    unfold populationVectorAt populationVector
    rw [unit_ratio]
  simp [starPoint,starAt,merJacobian12At,merJacobian14At,
    merJacobian12,merJacobian14,h,hv]

theorem merSignal_two (s x : ℝ) : merSignal 2 s x = signal s x := by
  norm_num [merSignal, merCoefficient, Finset.sum_range_succ, signal]

end QuartetKmer
