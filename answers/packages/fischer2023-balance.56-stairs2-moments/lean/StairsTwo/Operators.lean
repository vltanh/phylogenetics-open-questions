module

public import StairsTwo.CoefficientRows
import all StairsTwo.Defs

@[expose] public noncomputable section
namespace StairsTwo
open PowerSeries
open scoped PowerSeries BigOperators

abbrev xSeries : Series := PowerSeries.X

private def pdaCatalan : Series := mk (tcoeff .uniform)
private def pdaBase : Series := mk (fun i => ((2*i).choose i : ℕ))
private theorem pdaCatalan_eq : pdaCatalan = xSeries * (PowerSeries.map (Nat.castRingHom ℝ) catalanSeries) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [pdaCatalan]
  | succ k =>
    rw [pdaCatalan, coeff_mk, xSeries, coeff_succ_X_mul, coeff_map, catalanSeries_coeff]
    simp [tcoeff, cat_eq]

private theorem pdaCatalan_rec : pdaCatalan = xSeries + pdaCatalan ^ 2 := by
  let u := PowerSeries.map (Nat.castRingHom ℝ) catalanSeries
  have he : u ^ 2 * xSeries + 1 = u := by
    simpa only [map_add, map_pow, map_mul, map_one, map_X, xSeries] using
      congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  rw [pdaCatalan_eq]
  change xSeries * u = xSeries + (xSeries * u)^2
  nth_rw 1 [← he]
  ring

private theorem pdaCatalan_deriv : PowerSeries.derivative pdaCatalan = pdaBase := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, pdaCatalan, pdaBase, coeff_mk, coeff_mk]
  simp only [tcoeff, if_neg (show n+1 ≠ 0 by omega), Nat.add_sub_cancel, cat_eq]
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, mul_comm (n+1) (catalan n)] at h
  exact_mod_cast h

private theorem pda_inverse : pdaBase * (1 - 2*pdaCatalan) = 1 := by
  have h := congrArg (PowerSeries.derivative (R := ℝ)) pdaCatalan_rec
  change _ = PowerSeries.derivative (PowerSeries.X + pdaCatalan^2) at h
  rw [Derivation.map_add, derivative_X, derivative_pow, pdaCatalan_deriv] at h
  linear_combination h

private def yuleBase : Series := mk (fun _ => 1)
private def yuleFactor : Series := (1-xSeries)^2
private theorem yule_inverse : (1-xSeries)*yuleBase = 1 := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [yuleBase]
  | succ n => simp [xSeries, yuleBase, coeff_succ_X_mul]

private theorem yule_square : yuleBase^2 = mk (fun i => (i : ℝ)+1) := by
  rw [yuleBase, pow_two, ← mk_conv]
  apply PowerSeries.ext
  intro n
  simp [conv]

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

private def intZ (a : Coeff) (i : ℕ) : ℝ := if i=0 then 0 else a (i-1)/i

private theorem integral_derivative (a : Coeff) : derivative (mk (intZ a) : Series) = mk a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, coeff_mk, intZ, if_neg (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem integrated (F E : Series) (hF0 : constantCoeff F = 0)
    (hDer : derivative F = 2*yuleBase*F + E) :
    F = (mk (fun i => (i : ℝ)+1)) * mk (intZ (fun n => (coeff n) (yuleFactor * E))) := by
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

private theorem weighted_operator_uniform (F Q : Coeff)
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hrec : ∀ n, 2 ≤ n → F n = 2*conv (tcoeff .uniform) F n + Q n) :
    F = K .uniform Q := by
  have te : mk F = 2 * pdaCatalan * mk F + mk Q := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, map_add, mul_assoc, coeff_ofNat_mul, pdaCatalan, ← mk_conv, coeff_mk, coeff_mk]
    rcases n with _ | _ | n
    · simp [hF0, hQ0, conv]
    · norm_num [hF0, hF1, hQ1, conv, Finset.sum_range_succ]
    · exact hrec _ (by omega)
  have ht : mk F = (mk (K .uniform Q) : Series) := by
    change mk F = mk (conv _ _)
    rw [mk_conv, ← show pdaBase = mk (fun i => (↑((2*i).choose i) : ℝ)) from rfl]
    calc
      _ = pdaBase * (1 - 2*pdaCatalan) * mk F := by rw [pda_inverse, one_mul]
      _ = _ := by linear_combination pdaBase * te
  funext n
  simpa using congrArg (coeff n) ht

private theorem shift_series (F : Coeff) (hF0 : F 0 = 0) :
    (mk F : Series) = xSeries * mk (fun n => F (n+1)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [hF0]
  | succ n => rw [coeff_mk, xSeries, coeff_succ_X_mul, coeff_mk]

private theorem shift2_series (F : Coeff) (hF0 : F 0 = 0) (hF1 : F 1 = 0) :
    (mk F : Series) = xSeries^2 * mk (fun n => F (n+2)) := by
  rw [shift_series F hF0, shift_series _ hF1, ← mul_assoc, pow_two]

private theorem shifted_conv (F : Coeff) (hF0 : F 0 = 0) (n : ℕ) :
    conv (tcoeff .yule) F (n+2) = (coeff n) (yuleBase * mk (fun i => F (i+1))) := by
  have ht : mk (tcoeff .yule) = xSeries * yuleBase := by
    rw [shift_series _ (tcoeff_zero .yule), yuleBase]
    congr 1
  rw [← coeff_mk (n+2) (conv (tcoeff .yule) F), mk_conv, ht, shift_series F hF0]
  rw [show (xSeries*yuleBase)*(xSeries*mk (fun i => F (i+1))) =
      (yuleBase*mk (fun i => F (i+1)))*xSeries^2 by ring]
  rw [xSeries, pow_two, ← mul_assoc, coeff_succ_mul_X, coeff_succ_mul_X]

private theorem weighted_operator_yule (F Q : Coeff)
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hrec : ∀ n, 2 ≤ n → (↑(n-1 : ℕ) : ℝ)*F n = 2*conv (tcoeff .yule) F n + Q n) :
    F = K .yule Q := by
  let shifted := mk (fun n => F (n+1))
  let E : Series := mk (fun n => Q (n+2))
  have hshift : mk F = xSeries * shifted := shift_series F hF0
  have hder : derivative shifted = 2*yuleBase*shifted + E := by
    apply PowerSeries.ext
    intro n
    dsimp only [shifted, E]
    rw [coeff_derivative, coeff_mk, map_add, mul_assoc, coeff_ofNat_mul, coeff_mk]
    rw [show n+1+1 = n+2 by omega, mul_comm (F (n+2))]
    simpa only [show n+2-1 = n+1 by omega, Nat.cast_succ, shifted_conv F hF0] using hrec (n+2) (by omega)
  have hzero : constantCoeff shifted = 0 := by simp [shifted, hF1]
  have hforce : xSeries^2 * (yuleFactor*E) = yuleFactor * mk Q := by
    rw [shift2_series Q hQ0 hQ1]
    unfold E
    ring
  have hpref (n : ℕ) : (coeff n) (yuleFactor * E) = Q (n+2) - 2*Q (n+1) + Q n := by
    have hfixed := congrArg (coeff (n+2)) hforce
    rw [mul_comm (xSeries^2), xSeries, pow_two, ← mul_assoc, coeff_succ_mul_X, coeff_succ_mul_X] at hfixed
    rw [show yuleFactor * mk Q = mk Q - 2 * (mk Q * xSeries) + mk Q * xSeries^2 by unfold yuleFactor; ring]
      at hfixed
    simpa only [map_add, map_sub, coeff_ofNat_mul, xSeries, pow_two, ← mul_assoc,
      coeff_succ_mul_X, coeff_mk] using hfixed
  have hnumer : xSeries * mk (intZ (fun n => (coeff n) (yuleFactor * E))) =
      mk (fun i => if i<2 then 0 else (Q i - 2*Q (i-1) + Q (i-2))/(i-1 : ℕ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | _ | n
    · simp
    · rw [xSeries, coeff_succ_X_mul, coeff_mk, coeff_mk]
      simp [intZ]
    · rw [xSeries, coeff_succ_X_mul, coeff_mk, coeff_mk, intZ, if_neg (by omega), if_neg (by omega),
        Nat.add_sub_cancel, hpref]
      simp only [show n+1+1-1=n+1 by omega, show n+1+1-2=n by omega]
  have hsol : mk F = (mk (K .yule Q) : Series) := by
    rw [K, mk_conv, hshift, integrated shifted E hzero hder,
      ← mul_assoc, mul_comm xSeries, mul_assoc, hnumer]
  funext n
  simpa using congrArg (coeff n) hsol

theorem weighted_operator (M : Model) (F Q : Coeff)
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (h : ∀ n, 2 ≤ n → splitDivisor M n*F n = 2*conv (tcoeff M) F n + Q n) :
    F = K M Q := by
  cases M with
  | uniform =>
      apply weighted_operator_uniform F Q hF0 hF1 hQ0 hQ1
      intro n hn
      simpa [splitDivisor] using h n hn
  | yule => exact weighted_operator_yule F Q hF0 hF1 hQ0 hQ1 (fun n hn => h n hn)

end StairsTwo
