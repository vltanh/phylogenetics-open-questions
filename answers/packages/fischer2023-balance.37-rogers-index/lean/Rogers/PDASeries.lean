module

public import Rogers.Series
public import Rogers.Factorial
import all Rogers.Defs

@[expose] public noncomputable section
namespace Rogers
open PowerSeries
open scoped PowerSeries BigOperators

private def pdaCatalan : Series := mk c
private def pdaBase : Series := mk lP
private def pdaFirst (n : ℕ) : ℝ := c n * balancedFirst .uniform n
private def pdaSecond (n : ℕ) : ℝ := c n * balancedSecond .uniform n

private theorem pdaCatalan_eq : pdaCatalan = xSeries * (PowerSeries.map (Nat.castRingHom ℝ) catalanSeries) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [pdaCatalan, c]
  | succ k =>
    rw [pdaCatalan, coeff_mk, xSeries, coeff_succ_X_mul, coeff_map, catalanSeries_coeff, cat_coeff]
    rfl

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
  rw [coeff_derivative, pdaCatalan, pdaBase, coeff_mk, coeff_mk, cat_coeff, lP]
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, mul_comm (n+1) (catalan n)] at h
  exact_mod_cast h

private theorem pda_inverse : pdaBase * (1 - 2*pdaCatalan) = 1 := by
  have h := congrArg (PowerSeries.derivative (R := ℝ)) pdaCatalan_rec
  change _ = PowerSeries.derivative (PowerSeries.X + pdaCatalan^2) at h
  rw [Derivation.map_add, derivative_X, derivative_pow, pdaCatalan_deriv] at h
  linear_combination h

private theorem c_zero : c 0 = 0 := by simp [c]
private theorem first_zero : pdaFirst 0 = 0 := by simp [pdaFirst, c_zero]
private theorem second_zero : pdaSecond 0 = 0 := by simp [pdaSecond, c_zero]

private theorem pda_prob (n i : ℕ) (hi : 0 < i) (hj : 0 < n-i) :
    prob .uniform n i = c i * c (n-i) / c n := by
  have hn : 0 < n := by omega
  have hc (k : ℕ) (hk : 0 < k) : (cath (k-1) : ℝ) = c k := by
    obtain ⟨a,rfl⟩ : ∃ a, k = a+1 := ⟨k-1, by omega⟩
    rw [cat_coeff, Nat.add_sub_cancel, cath, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  simp only [prob, hc i hi, hc (n-i) hj, hc n hn]

private theorem cat_pos {n : ℕ} (hn : 0 < n) : 0 < c n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [cat_coeff, ← uniform_total]
  exact Nat.cast_pos.mpr (total_pos Model.uniform hn)

private theorem pda_first_rows (n : ℕ) (hn : 2 ≤ n) :
    pdaFirst n = ∑ i ∈ Finset.Ico 1 n,
      (pdaFirst i * c (n-i) + c i * pdaFirst (n-i) + if i=n-i then c i^2 else 0) := by
  rw [pdaFirst, first_recurrence _ n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Finset.mem_Ico.mp hi
  rw [pda_prob n i (by omega) (by omega)]
  have hcn := (cat_pos (n := n) (by omega)).ne'
  by_cases h : i=n-i
  · simp only [diagonal, if_pos h, pdaFirst]
    rw [← h]
    field_simp
    <;> ring
  · simp only [diagonal, if_neg h, pdaFirst]
    field_simp
    <;> ring

private theorem pda_second_rows (n : ℕ) (hn : 2 ≤ n) :
    pdaSecond n = ∑ i ∈ Finset.Ico 1 n,
      (pdaSecond i * c (n-i) + c i * pdaSecond (n-i) + 2 * pdaFirst i * pdaFirst (n-i) +
        if i=n-i then 4*c i*pdaFirst i else 0) := by
  rw [pdaSecond, second_recurrence _ n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Finset.mem_Ico.mp hi
  rw [pda_prob n i (by omega) (by omega)]
  have hcn := (cat_pos (n := n) (by omega)).ne'
  by_cases h : i=n-i
  · simp only [diagonal, if_pos h, pdaFirst, pdaSecond]
    rw [← h]
    field_simp
    <;> ring
  · simp only [diagonal, if_neg h, pdaFirst, pdaSecond]
    field_simp
    <;> ring

private theorem pda_first_eq :
    mk pdaFirst = 2 * pdaCatalan * mk pdaFirst + mk (evenLift (fun i => c i ^ 2)) := by
  apply PowerSeries.ext
  intro n
  rw [show 2 * pdaCatalan * mk pdaFirst = 2 * (mk c * mk pdaFirst) by unfold pdaCatalan; ring,
    map_add, coeff_ofNat_mul, branch_coeff c_zero first_zero, coeff_mk, coeff_mk]
  have hswap : (∑ i ∈ Finset.Ico 1 n, pdaFirst i * c (n-i)) =
      ∑ i ∈ Finset.Ico 1 n, c i * pdaFirst (n-i) := by
    rw [← branch_coeff first_zero c_zero, ← branch_coeff c_zero first_zero, mul_comm]
  rcases n with _ | _ | n
  · simp [first_zero, evenLift, c_zero]
  · simp [pdaFirst, evenLift]
  · rw [pda_first_rows _ (by omega), Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
      sum_diagonal _ _ (by simp [c_zero])]
    ring

private theorem pda_second_eq :
    mk pdaSecond = 2 * pdaCatalan * mk pdaSecond + 2 * mk pdaFirst * mk pdaFirst +
       mk (evenLift (fun i => 4 * c i * pdaFirst i)) := by
  apply PowerSeries.ext
  intro n
  rw [show 2 * pdaCatalan * mk pdaSecond = 2 * (mk c * mk pdaSecond) by unfold pdaCatalan; ring,
    show 2 * mk pdaFirst * mk pdaFirst = 2 * (mk pdaFirst * mk pdaFirst : Series) by ring,
    map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, branch_coeff c_zero second_zero,
    branch_coeff first_zero first_zero, coeff_mk, coeff_mk]
  have hswap : (∑ i ∈ Finset.Ico 1 n, pdaSecond i * c (n-i)) =
      ∑ i ∈ Finset.Ico 1 n, c i * pdaSecond (n-i) := by
    rw [← branch_coeff second_zero c_zero, ← branch_coeff c_zero second_zero, mul_comm]
  rcases n with _ | _ | n
  · simp [second_zero, evenLift, c_zero]
  · simp [pdaSecond, evenLift]
  · rw [pda_second_rows _ (by omega), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hswap, sum_diagonal _ _ (by simp [c_zero])]
    simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum]
    ring

private theorem pda_first_series : mk pdaFirst = (mk gP : Series) := by
  change _ = mk (conv _ _)
  rw [mk_conv, ← show pdaBase = mk lP from rfl]
  calc
    _ = pdaBase * (1 - 2*pdaCatalan) * mk pdaFirst := by rw [pda_inverse, one_mul]
    _ = _ := by linear_combination pdaBase * pda_first_eq

private theorem pda_second_series : mk pdaSecond = (mk hP : Series) := by
  change _ = mk (conv _ _)
  rw [mk_conv, ← show pdaBase = mk lP from rfl]
  have he : mk (fun k => 2 * conv gP gP k + 4 * evenLift (fun i => c i * gP i) k) =
      2 * mk pdaFirst * mk pdaFirst + (mk (evenLift (fun i => 4*c i*pdaFirst i)) : Series) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, map_add, mul_assoc, coeff_ofNat_mul, ← mk_conv, coeff_mk, coeff_mk]
    have eq : pdaFirst = gP := by
      funext n
      have h := congrArg (coeff n) pda_first_series
      simpa using h
    rw [eq]
    unfold evenLift
    split <;> ring
  rw [he]
  calc
    _ = pdaBase * (1 - 2*pdaCatalan) * mk pdaSecond := by rw [pda_inverse, one_mul]
    _ = _ := by linear_combination pdaBase * pda_second_eq

theorem pda_coefficients (n : ℕ) (hn : 0 < n) :
    balancedFirst .uniform n = g .uniform n ∧ balancedSecond .uniform n = h .uniform n := by
  have hc := (cat_pos hn).ne'
  have hf := congrArg (coeff n) pda_first_series
  have hs := congrArg (coeff n) pda_second_series
  simp only [coeff_mk, pdaFirst] at hf
  simp only [coeff_mk, pdaSecond] at hs
  simp only [g, h, eq_div_iff hc]
  exact ⟨by linarith, by linarith⟩

end Rogers
