module

public import PatternScreen.Model

set_option autoImplicit false

@[expose] public section

namespace PatternScreen
open scoped BigOperators
open PowerSeries

theorem projection_mass_upper {H J : Type*} [DecidableEq J]
    (mass : H → ℝ) (projection : H → J) (h : H) (hn : ∀ h', 0 ≤ mass h')
    (hs : Summable (fun h' => if projection h' = projection h then mass h' else 0)) :
    mass h ≤ restrictedMass mass projection (projection h) := by
  have hn' (x : H) : 0 ≤ (if projection x = projection h then mass x else 0) := by
    split <;> first | exact hn x | rfl
  simpa [restrictedMass] using hs.le_tsum h (fun x _ => hn' x)

theorem multiply_symbol_bounds {C : Type*} (cols : Finset C) (E cap : C → ℝ)
    (hn : ∀ c ∈ cols, 0 ≤ E c) (hb : ∀ c ∈ cols, E c ≤ cap c) :
    (∏ c ∈ cols, E c) ≤ ∏ c ∈ cols, cap c := by
  exact Finset.prod_le_prod₀ hn hb

theorem candidate_mass_bound (p pBound e eBound : ℝ)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hpBound : p ≤ pBound) (heBound : e ≤ eBound) :
    p * e ≤ pBound * eBound := by
  exact mul_le_mul hpBound heBound he (hp.trans hpBound)

theorem same_uniform_acceptance (u scale actual : ℝ) (bounds : List ℝ)
    (hs : 0 ≤ scale) (hb : ∀ b ∈ bounds, actual ≤ b) :
    screenedAccept u scale actual bounds ↔
      u < acceptThreshold scale actual := by
  have hmono : Monotone (acceptThreshold scale) :=
    fun _ _ h => min_le_min_left _ (mul_le_mul_of_nonneg_left h hs)
  exact ⟨And.right, fun ha => ⟨fun b hb' => ha.trans_le (hmono (hb b hb')), ha⟩⟩

theorem detailed_balance (wx wy qxy qyx : ℝ)
    (hx : 0 < wx) (hy : 0 < wy) (hqxy : 0 < qxy) (hqyx : 0 < qyx) :
    wx * qxy * acceptThreshold (qyx / (wx * qxy)) wy =
      wy * qyx * acceptThreshold (qxy / (wy * qyx)) wx := by
  have hxq : 0 < wx * qxy := mul_pos hx hqxy
  have hyq : 0 < wy * qyx := mul_pos hy hqyx
  rw [acceptThreshold, acceptThreshold, mul_min_of_nonneg _ _ hxq.le,
    mul_min_of_nonneg _ _ hyq.le, mul_one, mul_one]
  have l : wx * qxy * (qyx / (wx * qxy) * wy) = wy * qyx := by
    field_simp [hxq.ne']
  have r : wy * qyx * (qxy / (wy * qyx) * wx) = wx * qxy := by
    field_simp [hyq.ne']
  rw [l, r, min_comm]

private theorem series_convolve (f g : ℕ → ℝ) :
    PowerSeries.mk (convolve f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [convolve]

private theorem series_convolvePower (f : ℕ → ℝ) (a : ℕ) :
    PowerSeries.mk (convolvePower f a) = (PowerSeries.mk f) ^ a := by
  induction a with
  | zero =>
      ext n
      simp [convolvePower, coeff_one]
  | succ a ih =>
      rw [convolvePower, series_convolve, ih, pow_succ']

private theorem series_tail (c : ℝ) :
    PowerSeries.mk (tail c) = C (1-c) * rescale c (invOneSubPow ℝ 1).val := by
  ext n
  rw [coeff_mk, coeff_C_mul, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose,
    coeff_mk]
  simp [tail]

private theorem series_dead (c d f : ℝ) :
    PowerSeries.mk (deadFamily c d f) = C d + C f * (X * PowerSeries.mk (tail c)) := by
  ext n
  rw [coeff_mk, map_add, coeff_C, coeff_C_mul, show X = (X : ℝ⟦X⟧)^1 by simp,
    coeff_X_pow_mul']
  cases n <;> simp [deadFamily]

private theorem geometric_series_power (c : ℝ) (j : ℕ) :
    (rescale c (invOneSubPow ℝ 1).val)^j = rescale c (invOneSubPow ℝ j).val := by
  induction j with
  | zero => simp [invOneSubPow_zero]
  | succ j ih =>
      rw [pow_succ, ih, invOneSubPow_add, Units.val_mul, map_mul]

private theorem block_term_coefficient (c d f : ℝ) (a b j : ℕ) :
    coeff b (PowerSeries.mk (tail c) *
      ((C f * (X * PowerSeries.mk (tail c)))^j * (C d)^(a-j) *
        (a.choose j : ℝ⟦X⟧))) =
      if j ≤ b then
        (a.choose j : ℝ) * (b.choose j : ℝ) * d^(a-j) * f^j * (1-c)^(j+1) * c^(b-j)
      else 0 := by
  have hsc : (a.choose j : ℝ⟦X⟧) = C (a.choose j : ℝ) := by simp
  have ht :
      PowerSeries.mk (tail c) *
        ((C f * (X * PowerSeries.mk (tail c)))^j * (C d)^(a-j) *
          (a.choose j : ℝ⟦X⟧)) =
        C ((a.choose j : ℝ) * d^(a-j) * f^j * (1-c)^(j+1)) *
          (X^j * rescale c (invOneSubPow ℝ (j+1)).val) := by
    rw [hsc, series_tail, ← geometric_series_power c (j+1)]
    simp only [mul_pow, map_mul, map_pow, pow_succ]
    ring
  rw [ht, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
      Nat.add_sub_of_le h]
    ring
  · simp

theorem block_coefficient_formula (c d f : ℝ) (a b : ℕ) :
    convolve (tail c) (convolvePower (deadFamily c d f) a) b =
      blockFormula c d f a b := by
  rw [← coeff_mk b (convolve (tail c) (convolvePower (deadFamily c d f) a)),
    series_convolve, series_convolvePower, series_dead,
    add_comm (C d), add_pow, Finset.mul_sum, map_sum]
  simp_rw [block_term_coefficient]
  unfold blockFormula
  have hsub : Finset.range (min a b + 1) ⊆ Finset.range (a+1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl (fun j hj => by
      have hb : j ≤ b := by have := Finset.mem_range.mp hj; omega
      rw [ite_eq_left hb])
  · intro j hj hn
    have hb : ¬ j ≤ b := by
      have ha := Finset.mem_range.mp hj
      simp only [Finset.mem_range] at hn
      omega
    rw [ite_eq_right hb]

theorem block_reversal (rho d f : ℝ) (a b : ℕ) :
    rho ^ a * blockFormula (rho * d) d f a b =
      rho ^ b * blockFormula (rho * d) d f b a := by
  unfold blockFormula
  rw [Nat.min_comm b a, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ min a b := by simpa using Finset.mem_range.mp hj
  have ha := hj'.trans (min_le_left a b)
  have hb := hj'.trans (min_le_right a b)
  have hpow : rho^a * rho^(b-j) = rho^b * rho^(a-j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  simp only [mul_pow]
  calc
    _ = (rho^a * rho^(b-j)) *
        ((a.choose j : ℝ) * (b.choose j : ℝ) * d^(a-j) * d^(b-j) *
          f^j * (1-rho*d)^(j+1)) := by ring
    _ = (rho^b * rho^(a-j)) *
        ((a.choose j : ℝ) * (b.choose j : ℝ) * d^(a-j) * d^(b-j) *
          f^j * (1-rho*d)^(j+1)) := by rw [hpow]
    _ = _ := by ring

private theorem gap_product_reversal (rho d f : ℝ) (gaps : List (ℕ × ℕ)) :
    rho ^ (gaps.map Prod.fst).sum *
        (gaps.map (fun p => blockFormula (rho*d) d f p.1 p.2)).prod =
      rho ^ (gaps.map Prod.snd).sum *
        (gaps.map (fun p => blockFormula (rho*d) d f p.2 p.1)).prod := by
  induction gaps with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
      calc
        _ = (rho ^ p.1 * blockFormula (rho*d) d f p.1 p.2) *
            (rho ^ (rest.map Prod.fst).sum *
              (rest.map (fun q => blockFormula (rho*d) d f q.1 q.2)).prod) := by ring
        _ = (rho ^ p.2 * blockFormula (rho*d) d f p.2 p.1) *
            (rho ^ (rest.map Prod.snd).sum *
              (rest.map (fun q => blockFormula (rho*d) d f q.2 q.1)).prod) := by
              rw [block_reversal, ih]
        _ = _ := by ring

theorem pair_pattern_reversal (rho alpha d f : ℝ) (gaps : List (ℕ × ℕ)) :
    pairPattern rho alpha (rho * d) d f gaps =
      pairPattern rho alpha (rho * d) d f (gaps.map fun v => (v.2, v.1)) := by
  unfold pairPattern
  simp only [List.length_map, List.map_map, Function.comp_def, pow_add]
  calc
    _ = ((1-rho) * rho^(gaps.length-1) * alpha^(gaps.length-1)) *
        (rho ^ (gaps.map Prod.fst).sum *
          (gaps.map (fun p => blockFormula (rho*d) d f p.1 p.2)).prod) := by ring
    _ = ((1-rho) * rho^(gaps.length-1) * alpha^(gaps.length-1)) *
        (rho ^ (gaps.map Prod.snd).sum *
          (gaps.map (fun p => blockFormula (rho*d) d f p.2 p.1)).prod) := by
          rw [gap_product_reversal]
    _ = _ := by ring

end PatternScreen
