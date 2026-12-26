module

public import Rogers.Series
public import Rogers.Factorial
import all Rogers.Defs

@[expose] public noncomputable section
namespace Rogers
open PowerSeries
open scoped PowerSeries BigOperators

private def yuleBase : Series := mk (fun _ => 1)
private def yuleFactor : Series := (1-xSeries)^2
private def yuleFirst (n : ℕ) : ℝ := balancedFirst .yule (n+1)
private def yuleSecond (n : ℕ) : ℝ := balancedSecond .yule (n+1)

private theorem yule_inverse : (1-xSeries)*yuleBase = 1 := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [yuleBase]
  | succ n => simp [xSeries, yuleBase, coeff_succ_X_mul]

private theorem yule_square : yuleBase^2 = mk lY := by
  rw [yuleBase, pow_two, ← mk_conv]
  apply PowerSeries.ext
  intro n
  simp [conv, lY]

private theorem yule_factor_coeff :
    yuleFactor = mk (fun i => if i=0 then 1 else if i=1 then -2 else if i=2 then 1 else 0) := by
  rw [show yuleFactor = (1 - 2*xSeries + xSeries^2) by unfold yuleFactor; ring]
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | _ | n <;>
    simp [xSeries, coeff_X, coeff_X_pow, coeff_ofNat_mul]

private theorem yule_factor_derivative :
    derivative yuleFactor = -2*(1 - xSeries) := by
  unfold yuleFactor xSeries
  rw [derivative_pow]
  have hd : derivative (1 - PowerSeries.X : Series) = -1 := by
    rw [map_sub, derivative_one, derivative_X, zero_sub]
  rw [hd]
  ring

private theorem yule_times_factor :
    yuleFactor * yuleBase = 1-xSeries := by
  unfold yuleFactor
  rw [pow_two, mul_assoc, yule_inverse, mul_one]

private theorem yule_square_cancel :
    yuleBase^2 * yuleFactor = 1 := by
  unfold yuleFactor
  rw [← mul_pow, mul_comm yuleBase, yule_inverse, one_pow]

private theorem integral_derivative (a : Coeff) : derivative (mk (intZ a) : Series) = mk a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, coeff_mk, intZ, if_neg (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem integrated (F E : Series) (hF0 : constantCoeff F = 0)
    (hDer : derivative F = 2*yuleBase*F + E) :
    F = (mk lY) * mk (intZ (fun n => (coeff n) (yuleFactor * E))) := by
  have hder : derivative (yuleFactor * F) = yuleFactor * E := by
    rw [Derivation.leibniz, yule_factor_derivative, hDer]
    simp only [smul_eq_mul]
    have he : yuleFactor * (2 * yuleBase) = 2 * (1 - xSeries) := by
      rw [show yuleFactor * (2 * yuleBase) = 2 * (yuleFactor * yuleBase) by ring, yule_times_factor]
    rw [mul_add, ← mul_assoc yuleFactor, he]
    ring
  have hin : yuleFactor * F = mk (intZ (fun n => (coeff n) (yuleFactor * E))) := by
    apply derivative.ext
    · rw [hder, integral_derivative]
      apply PowerSeries.ext
      intro n
      simp
    · rw [map_mul, hF0, mul_zero, ← coeff_zero_eq_constantCoeff, coeff_mk]
      simp [intZ]
  rw [← hin, ← yule_square, ← mul_assoc, yule_square_cancel, one_mul]

private theorem shifted_diagonal (n : ℕ) (f : Coeff) :
    (∑ i ∈ Finset.Ico 1 (n+2), if i=n+2-i then f (i-1) else 0) = evenLift f n := by
  let F : Coeff := fun i => if i=0 then 0 else f (i-1)
  have hf : F 0 = 0 := by simp [F]
  have hs : (∑ i ∈ Finset.Ico 1 (n+2), if i=n+2-i then f (i-1) else 0) =
      ∑ i ∈ Finset.Ico 1 (n+2), if i=n+2-i then F i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_Ico.mp hi).1
    simp [F, show i ≠ 0 by omega]
  rw [hs, sum_diagonal _ _ hf]
  have hpar : (2 ∣ n+2) ↔ 2 ∣ n := by omega
  unfold evenLift
  simp [hpar, F, show (n+2)/2 ≠ 0 by omega, show (n+2)/2-1=n/2 by omega]

private theorem numY_deriv_formula (n : ℕ) (hn : 0 < n) :
    (coeff n) (derivative (mk numY) : Series) = 2*(-1 : ℝ)^(n+2) := by
  rw [coeff_derivative, coeff_mk, numY, if_neg (by omega), if_neg (by omega),
    Nat.cast_add, Nat.cast_one, sub_zero]
  field_simp

private theorem numY_derivative_left :
    (1+xSeries) * derivative (mk numY : Series) = 1-xSeries := by
  rw [add_mul, one_mul, xSeries]
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | n
  · rw [map_add, coeff_zero_X_mul, coeff_derivative, coeff_mk, map_sub, coeff_one, coeff_X]
    norm_num [numY]
  · norm_num [coeff_derivative, coeff_succ_X_mul, coeff_X, numY]
  · rw [map_add, coeff_succ_X_mul, numY_deriv_formula _ (by omega),
      numY_deriv_formula _ (by omega), map_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega)]
    rw [pow_succ (-1 : ℝ) (n+1+2)]
    ring

private theorem even_ones_inverse :
    (1 - xSeries^2) * (mk (evenLift (fun _ => 1)) : Series) = 1 := by
  rw [sub_mul, one_mul, mul_comm (xSeries^2)]
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | n
  · rw [map_sub, coeff_mk, xSeries, coeff_mul_X_pow', coeff_one]
    norm_num [evenLift]
  · rw [map_sub, coeff_mk, xSeries, coeff_mul_X_pow', coeff_one]
    norm_num [evenLift]
  · rw [map_sub, coeff_mk, xSeries, coeff_mul_X_pow', coeff_one, if_pos (by omega), coeff_mk,
      if_neg (by omega), show n+1+1-2=n by omega]
    simp [evenLift, show (2 ∣ n+1+1) ↔ 2 ∣ n by omega]

private theorem numY_derivative :
    derivative (mk numY : Series) = yuleFactor * mk (evenLift (fun _ => 1)) := by
  have hn : (1+xSeries : Series) ≠ 0 := by
    intro h
    have hh := congrArg (coeff 0) h
    simp [xSeries, coeff_X] at hh
  apply mul_left_cancel₀ hn
  rw [numY_derivative_left, ← mul_assoc]
  change _ = (1 + xSeries) * (1 - xSeries)^2 * _
  rw [show (1+xSeries)*(1-xSeries)^2 = (1-xSeries)*(1-xSeries^2) by ring,
    mul_assoc, even_ones_inverse, mul_one]

private theorem yule_first_rows (n : ℕ) :
    (n+1 : ℝ) * yuleFirst (n+1) = ∑ i ∈ Finset.Ico 1 (n+2),
      (yuleFirst (i-1) + yuleFirst (n+1-i) + if i=n+2-i then 1 else 0) := by
  change _ * balancedFirst .yule (n+2) = _
  rw [first_recurrence _ _ (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Finset.mem_Ico.mp hi
  rw [prob, show n+2-1=n+1 by omega, Nat.cast_succ, ← mul_assoc]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hn, one_mul]
  simp only [yuleFirst, diagonal, show i-1+1=i by omega, show n+1-i+1=n+2-i by omega]

private theorem yule_second_rows (n : ℕ) :
    (n+1 : ℝ) * yuleSecond (n+1) = ∑ i ∈ Finset.Ico 1 (n+2),
      (yuleSecond (i-1) + yuleSecond (n+1-i) +
        2*yuleFirst (i-1)*yuleFirst (n+1-i) + if i=n+2-i then 4*yuleFirst (i-1) else 0) := by
  change _ * balancedSecond .yule (n+2) = _
  rw [second_recurrence _ _ (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Finset.mem_Ico.mp hi
  rw [prob, show n+2-1=n+1 by omega, Nat.cast_succ, ← mul_assoc]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hn, one_mul]
  simp only [yuleFirst, yuleSecond, diagonal, show i-1+1=i by omega,
    show n+1-i+1=n+2-i by omega]
  by_cases h : i=n+2-i
  · simp only [if_pos h]
    rw [← h]
    ring
  · simp only [if_neg h]
    ring

private theorem reflected_sum (f : Coeff) (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 (n+2), f (i-1)) = ∑ i ∈ Finset.Ico 1 (n+2), f (n+1-i) := by
  calc
    _ = (coeff n) (mk f * (mk (fun _ => 1) : Series)) := by rw [shifted_branch_coeff]; simp
    _ = (coeff n) ((mk (fun _ => 1) : Series) * mk f) := by rw [mul_comm]
    _ = _ := by rw [shifted_branch_coeff]; simp

private theorem yule_first_eq :
    derivative (mk yuleFirst : Series) = 2*yuleBase*mk yuleFirst + mk (evenLift (fun _ => 1)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, mul_comm (yuleFirst (n+1)),
    show 2*yuleBase*mk yuleFirst = 2*(mk (fun _ => 1) * mk yuleFirst) by unfold yuleBase; ring,
    map_add, coeff_ofNat_mul, shifted_branch_coeff, coeff_mk, yule_first_rows,
    Finset.sum_add_distrib, Finset.sum_add_distrib, shifted_diagonal n (fun _ => 1)]
  have hs := reflected_sum yuleFirst n
  simp [hs]
  ring

private theorem yule_second_eq :
    derivative (mk yuleSecond : Series) =
      2*yuleBase*mk yuleSecond + (2*mk yuleFirst*mk yuleFirst + mk (evenLift (fun i => 4*yuleFirst i))) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, mul_comm (yuleSecond (n+1)),
    show 2*yuleBase*mk yuleSecond = 2*(mk (fun _ => 1) * mk yuleSecond) by unfold yuleBase; ring,
    show 2*mk yuleFirst*mk yuleFirst = 2*(mk yuleFirst * mk yuleFirst : Series) by ring,
    map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, shifted_branch_coeff, shifted_branch_coeff,
    coeff_mk, yule_second_rows, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    shifted_diagonal n (fun i => 4*yuleFirst i)]
  have hs := reflected_sum yuleSecond n
  simp only [hs, one_mul, mul_assoc, ← Finset.mul_sum]
  ring

private theorem first_series : mk yuleFirst = (mk gY : Series) := by
  rw [integrated _ _ (by simp [yuleFirst]) yule_first_eq]
  unfold gY
  rw [mk_conv]
  congr 1
  apply derivative.ext
  · rw [integral_derivative, numY_derivative]
    apply PowerSeries.ext
    intro n
    simp
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk, coeff_mk]
    simp [intZ, numY]

private theorem second_series : mk yuleSecond = (mk hY : Series) := by
  rw [integrated _ _ (by simp [yuleSecond]) yule_second_eq]
  unfold hY
  rw [mk_conv, yule_factor_coeff]
  have he : (2*mk yuleFirst*mk yuleFirst +
      mk (evenLift (fun i => 4*yuleFirst i)) : Series) = mk kerY := by
    have eq : yuleFirst = gY := by
      funext n
      have h := congrArg (coeff n) first_series
      simpa using h
    apply PowerSeries.ext
    intro n
    rw [eq, map_add, mul_assoc, coeff_ofNat_mul, ← mk_conv, coeff_mk, coeff_mk, coeff_mk, kerY]
    unfold evenLift
    split <;> ring
  rw [he]
  congr 2
  funext n
  rw [← mk_conv]
  simp only [coeff_mk]

theorem yule_coefficients (n : ℕ) (hn : 0 < n) :
    balancedFirst .yule n = g .yule n ∧ balancedSecond .yule n = h .yule n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  have hf := congrArg (coeff k) first_series
  have hs := congrArg (coeff k) second_series
  simp only [coeff_mk, yuleFirst, yuleSecond] at hf hs
  exact ⟨by simpa [g] using hf, by simpa [h] using hs⟩

end Rogers
