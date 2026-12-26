import MultiplicityBalance.Concentration

set_option autoImplicit false

noncomputable section

namespace MultiplicityBalance

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem clock_orbit_total (A B C : ℝ) :
    ∑ i, clockOrbit A B C i = A + B + 2 * C := by
  norm_num [clockOrbit, Fin.sum_univ_succ]
  <;> ring

theorem clock_orbit_positive {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∀ i, 0 < clockOrbit A B C i := by
  intro i
  fin_cases i <;> simp [clockOrbit, hA, hB, hC]

theorem correlation_orbit_order {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    0 < (1 - x) / 4 ∧ (1 - x) / 4 < (1 + x - 2 * y) / 4 ∧
      (1 + x - 2 * y) / 4 < (1 + x + 2 * y) / 4 ∧
      ∑ i, correlationOrbit x y i = 1 := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [correlationOrbit, clock_orbit_total]
  ring

/-- Three pair correlations determine the four complementary-pattern orbits. -/
theorem orbit_recovery_from_correlations {A B C D x y : ℝ}
    (ht : A + B + C + D = 1)
    (hAB : A + B - C - D = x)
    (hAC : A - B + C - D = y)
    (hBC : A - B - C + D = y) :
    A = (1 + x + 2 * y) / 4 ∧ B = (1 + x - 2 * y) / 4 ∧
      C = (1 - x) / 4 ∧ D = (1 - x) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem coalescent_correlation_domain {h t f : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (hf : 0 < f) :
    0 < Real.exp (-h * (t + f)) / (1 + h) ∧
      Real.exp (-h * (t + f)) / (1 + h) < Real.exp (-h * t) / (1 + h) ∧
      Real.exp (-h * t) / (1 + h) < 1 := by
  have hden : 0 < 1 + h := by linarith
  have he := Real.exp_le_one_iff.mpr (by nlinarith : -h * t ≤ 0)
  refine ⟨div_pos (Real.exp_pos _) hden, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith)) hden
  · exact (div_lt_one hden).mpr (by linarith)

/-- Explicit coordinates for the complete closed clock-CFN orbit model. -/
theorem ordered_orbit_coordinates {A B C : ℝ}
    (hC : 0 ≤ C) (hBC : C ≤ B) (hAB : B ≤ A) (ht : A + B + 2 * C = 1) :
    0 ≤ A - B ∧ A - B ≤ 1 - 4 * C ∧ 1 - 4 * C ≤ 1 ∧
      correlationOrbit (1 - 4 * C) (A - B) = clockOrbit A B C := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hA : (1 + (1 - 4 * C) + 2 * (A - B)) / 4 = A := by linarith
  have hB : (1 + (1 - 4 * C) - 2 * (A - B)) / 4 = B := by linarith
  have hC' : (1 - (1 - 4 * C)) / 4 = C := by ring
  simp only [correlationOrbit, hA, hB, hC']

/-- Literal two-state pruning, including complementary patterns. -/
theorem clock_pattern_orbits (a b : ℝ) :
    clockPattern a b false false false + clockPattern a b true true true =
      (1 + a ^ 2 + 2 * (a * b) ^ 2) / 4 ∧
    clockPattern a b false false true + clockPattern a b true true false =
      (1 + a ^ 2 - 2 * (a * b) ^ 2) / 4 ∧
    clockPattern a b false true false + clockPattern a b true false true =
      (1 - a ^ 2) / 4 ∧
    clockPattern a b false true true + clockPattern a b true false false =
      (1 - a ^ 2) / 4 := by
  norm_num [clockPattern, cfnTransition, Fintype.sum_bool]
  <;> (repeat' constructor) <;> ring

theorem clock_cfn_realization {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ a ^ 2 = x ∧ (a * b) ^ 2 = y := by
  have hx0 : 0 < x := lt_trans hy hyx
  have hd : 0 < y / x := div_pos hy hx0
  have hd1 : y / x < 1 := (div_lt_one hx0).mpr hyx
  refine ⟨Real.sqrt x, Real.sqrt (y / x), Real.sqrt_pos.mpr hx0,
    ?_, Real.sqrt_pos.mpr hd, ?_, Real.sq_sqrt hx0.le, ?_⟩
  · nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  · nlinarith [Real.sq_sqrt hd.le, Real.sqrt_nonneg (y / x)]
  · rw [mul_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hd.le]
    field_simp [hx0.ne']
    <;> ring

theorem correlation_orbit_mixture {L : Type*} [Fintype L]
    (p : Weights L) (x y : L → ℝ) :
    (fun i => mean p (fun l => correlationOrbit (x l) (y l) i)) =
      correlationOrbit (mean p x) (mean p y) := by
  have hm (u v w : ℝ) :
      mean p (fun l => (u + v * x l + w * y l) / 4) =
        (u + v * mean p x + w * mean p y) / 4 := by
    have hpoint (l : L) : p.value l * ((u + v * x l + w * y l) / 4) =
        (u * p.value l + v * (p.value l * x l) + w * (p.value l * y l)) / 4 := by ring
    unfold mean
    simp_rw [hpoint]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, p.total, mul_one]
  funext i
  fin_cases i
  · simpa [correlationOrbit, clockOrbit] using hm 1 1 2
  · simpa [correlationOrbit, clockOrbit, sub_eq_add_neg] using hm 1 1 (-2)
  · simpa [correlationOrbit, clockOrbit, sub_eq_add_neg] using hm 1 (-1) 0
  · simpa [correlationOrbit, clockOrbit, sub_eq_add_neg] using hm 1 (-1) 0

theorem mixture_is_strict_clock {L : Type*} [Fintype L]
    (p : Weights L) (x y : L → ℝ)
    (hy : ∀ l, 0 < y l) (hyx : ∀ l, y l < x l) (hx : ∀ l, x l < 1) :
    0 < mean p y ∧ mean p y < mean p x ∧ mean p x < 1 := by
  refine ⟨?_, mean_strict p hyx, ?_⟩
  · simpa only [mean_const] using mean_strict p hy
  · simpa only [mean_const] using mean_strict p hx

lemma log_tangent (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  have he : u * (v / u - 1) = v - u := by field_simp [hu.ne'] <;> ring
  simpa only [he] using hm

lemma log_tangent_strict (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    u * (Real.log v - Real.log u) < v - u := by
  have hn : v / u ≠ 1 := by
    intro he
    exact hne ((div_eq_one_iff_eq hu.ne').mp he).symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hv hu) hn
  rw [Real.log_div hv.ne' hu.ne'] at h
  have hm := mul_lt_mul_of_pos_left h hu
  have he : u * (v / u - 1) = v - u := by field_simp [hu.ne'] <;> ring
  simpa only [he] using hm

/-- Finite Gibbs inequality, with an exact equality characterization. -/
theorem finite_gibbs {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpt : ∑ i, p i = 1) (hqt : ∑ i, q i = 1) :
    finiteLogScore p q ≤ finiteLogScore p p := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => log_tangent (p i) (q i) (hp i) (hq i))
  simpa only [mul_sub, Finset.sum_sub_distrib, hpt, hqt, sub_self,
    finiteLogScore, sub_nonpos] using hs

theorem finite_gibbs_strict {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpt : ∑ i, p i = 1) (hqt : ∑ i, q i = 1) (hne : p ≠ q) :
    finiteLogScore p q < finiteLogScore p p := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra h
    exact hne (funext (fun j => by simpa using not_exists.mp h j))
  have hs := Finset.sum_lt_sum
    (fun i (_ : i ∈ Finset.univ) => log_tangent (p i) (q i) (hp i) (hq i))
    ⟨j, Finset.mem_univ j, log_tangent_strict (p j) (q j) (hp j) (hq j) hj⟩
  simpa only [mul_sub, Finset.sum_sub_distrib, hpt, hqt, sub_self,
    finiteLogScore, sub_lt_zero] using hs

theorem finite_gibbs_equality {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpt : ∑ i, p i = 1) (hqt : ∑ i, q i = 1) :
    finiteLogScore p q = finiteLogScore p p ↔ p = q := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_lt (finite_gibbs_strict p q hp hq hpt hqt hn)) h
  · intro h; rw [h]

lemma orbit_score_as_finite (a b c d A B C : ℝ) :
    orbitLogScore a b c d A B C =
      finiteLogScore (clockOrbit a b ((c + d) / 2)) (clockOrbit A B C) := by
  norm_num [orbitLogScore, finiteLogScore, clockOrbit, Fin.sum_univ_succ]
  <;> ring

theorem unpooled_fit_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤ orbitLogScore a b c d a b ((c + d) / 2) := by
  rw [orbit_score_as_finite, orbit_score_as_finite]
  exact finite_gibbs _ _
    (clock_orbit_positive ha hb (by linarith)) (clock_orbit_positive hA hB hC)
    (by rw [clock_orbit_total]; linarith) (by rw [clock_orbit_total]; exact hQt)

theorem unpooled_fit_strict {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hQt : A + B + 2 * C = 1)
    (hne : clockOrbit a b ((c + d) / 2) ≠ clockOrbit A B C) :
    orbitLogScore a b c d A B C < orbitLogScore a b c d a b ((c + d) / 2) := by
  rw [orbit_score_as_finite, orbit_score_as_finite]
  exact finite_gibbs_strict _ _
    (clock_orbit_positive ha hb (by linarith)) (clock_orbit_positive hA hB hC)
    (by rw [clock_orbit_total]; linarith) (by rw [clock_orbit_total]; exact hQt) hne

/-- On the explicit positive-count neighborhood, fitting all branch parameters
cannot rescue either competing topology. The other competitor follows by c,d exchange. -/
theorem wrong_topology_strictly_worse {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hbc : c < b) (hbd : d < b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBC : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a c b d A B C < orbitLogScore a b c d a b ((c + d) / 2) := by
  by_cases he : clockOrbit a b ((c + d) / 2) = clockOrbit A B C
  · have heA : a = A := by simpa [clockOrbit] using congrFun he 0
    have heB : b = B := by simpa [clockOrbit] using congrFun he 1
    have heC : (c + d) / 2 = C := by simpa [clockOrbit] using congrFun he 2
    have hCB : C < B := by linarith
    have hp := mul_pos (sub_pos.mpr hbc) (sub_pos.mpr (Real.log_lt_log hC hCB))
    rw [← cfn_likelihood_contrast a b c d A B C] at hp
    have hh : orbitLogScore a c b d A B C < orbitLogScore a b c d A B C := by
      simpa only [orbitLogScore, sub_pos] using hp
    simpa only [← heA, ← heB, ← heC] using hh
  · have hs := unpooled_fit_strict ha hb hc hd ht hA hB hC hQt he
    have hw := cfn_likelihood_dominance a b c d A B C hbc.le hC hBC
    exact lt_of_le_of_lt hw hs

/-- A concrete open neighborhood where the fitted ML topology is unique. -/
theorem positive_ml_neighborhood {a b c d : ℝ}
    (hab : b < a) (hbc : c < b) (hbd : d < b) (hc : 0 < c) (hd : 0 < d) :
    0 < a ∧ 0 < b ∧ 0 < (c + d) / 2 ∧
      (c + d) / 2 < b ∧ b < a ∧ clockFit a b c d = clockOrbit a b ((c + d) / 2) := by
  have hb : 0 < b := lt_trans hc hbc
  have hu : (c + d) / 2 < b := by linarith
  refine ⟨lt_trans hb hab, hb, by linarith, hu, hab, ?_⟩
  simp [clockFit, hab.le, hu.le]

lemma weighted_log_tangent (n u v : ℝ) (hn : 0 ≤ n) (hu : 0 < u) (hv : 0 < v) :
    n * Real.log v - n * Real.log u ≤ n / u * (v - u) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hn
  calc
    _ = n * (Real.log v - Real.log u) := by ring
    _ ≤ n * (v / u - 1) := hm
    _ = _ := by field_simp [hu.ne'] <;> ring

lemma orbit_score_tangent {a b c d A B C U V W : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcd : 0 ≤ c + d)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    orbitLogScore a b c d A B C - orbitLogScore a b c d U V W ≤
      a / U * (A - U) + b / V * (B - V) + (c + d) / W * (C - W) := by
  have h₀ := weighted_log_tangent a U A ha hU hA
  have h₁ := weighted_log_tangent b V B hb hV hB
  have h₂ := weighted_log_tangent (c + d) W C hcd hW hC
  unfold orbitLogScore
  linarith

theorem first_pool_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hab : a ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤
      orbitLogScore a b c d ((a + b) / 2) ((a + b) / 2) ((c + d) / 2) := by
  have hu : 0 < (a + b) / 2 := by linarith
  have hw : 0 < (c + d) / 2 := by linarith
  have h := orbit_score_tangent ha.le hb.le (by linarith : 0 ≤ c + d)
    hA hB hC hu hu hw
  have he : a / ((a + b) / 2) * (A - (a + b) / 2) +
      b / ((a + b) / 2) * (B - (a + b) / 2) +
      (c + d) / ((c + d) / 2) * (C - (c + d) / 2) =
        (a - b) / (a + b) * (A - B) := by
    calc
      _ = a / ((a + b) / 2) * A + b / ((a + b) / 2) * B +
          2 * C - (a + b + c + d) := by
        field_simp [show a + b ≠ 0 by linarith, show c + d ≠ 0 by linarith]
        <;> ring
      _ = a / ((a + b) / 2) * A + b / ((a + b) / 2) * B +
          2 * C - (A + B + 2 * C) := by rw [ht, hQt]
      _ = _ := by field_simp [show a + b ≠ 0 by linarith]; ring
  rw [he] at h
  have hn : (a - b) / (a + b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (by linarith)
  have hp := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hBA)
  linarith

theorem last_pool_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hbc : 2 * b ≤ c + d)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤
      orbitLogScore a b c d a ((b + c + d) / 3) ((b + c + d) / 3) := by
  have hu : 0 < (b + c + d) / 3 := by linarith
  have h := orbit_score_tangent ha.le hb.le (by linarith : 0 ≤ c + d)
    hA hB hC ha hu hu
  have he : a / a * (A - a) + b / ((b + c + d) / 3) * (B - (b + c + d) / 3) +
      (c + d) / ((b + c + d) / 3) * (C - (b + c + d) / 3) =
        (2 * b - c - d) / (b + c + d) * (B - C) := by
    calc
      _ = A + b / ((b + c + d) / 3) * B +
          (c + d) / ((b + c + d) / 3) * C - (a + b + c + d) := by
        field_simp [ha.ne', show b + c + d ≠ 0 by linarith]
        <;> ring
      _ = A + b / ((b + c + d) / 3) * B +
          (c + d) / ((b + c + d) / 3) * C - (A + B + 2 * C) := by rw [ht, hQt]
      _ = _ := by field_simp [show b + c + d ≠ 0 by linarith]; ring
  rw [he] at h
  have hn : (2 * b - c - d) / (b + c + d) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hp := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hCB)
  linarith

theorem uniform_pool_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (ha1 : a ≤ 1 / 4) (hab1 : a + b ≤ 1 / 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤ orbitLogScore a b c d (1 / 4) (1 / 4) (1 / 4) := by
  have h := orbit_score_tangent ha.le hb.le (by linarith : 0 ≤ c + d)
    hA hB hC (U := 1 / 4) (V := 1 / 4) (W := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have he : a / (1 / 4) * (A - 1 / 4) + b / (1 / 4) * (B - 1 / 4) +
      (c + d) / (1 / 4) * (C - 1 / 4) =
        (4 * a - 1) * (A - B) + (4 * a + 4 * b - 2) * (B - C) := by
    linear_combination (4 * C - 1) * ht + hQt
  rw [he] at h
  have h₀ := mul_nonpos_of_nonpos_of_nonneg (by linarith : 4 * a - 1 ≤ 0)
    (sub_nonneg.mpr hBA)
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (by linarith : 4 * a + 4 * b - 2 ≤ 0)
    (sub_nonneg.mpr hCB)
  linarith

/-- The explicit PAV fit is feasible and positive whenever all empirical orbits are positive. -/
theorem clock_fit_feasible {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) :
    (∀ i, 0 < clockFit a b c d i) ∧
    clockFit a b c d 2 ≤ clockFit a b c d 1 ∧
    clockFit a b c d 1 ≤ clockFit a b c d 0 ∧
    clockFit a b c d 0 + clockFit a b c d 1 + 2 * clockFit a b c d 2 = 1 := by
  unfold clockFit
  split_ifs with hba hu hlast hfirst
  · refine ⟨clock_orbit_positive ha hb (by linarith), ?_, ?_, ?_⟩
    all_goals norm_num [clockOrbit] <;> linarith
  · refine ⟨clock_orbit_positive ha (by linarith) (by linarith), ?_, ?_, ?_⟩
    all_goals norm_num [clockOrbit] <;> linarith
  · norm_num [clockOrbit]
  · refine ⟨clock_orbit_positive (by linarith) (by linarith) (by linarith), ?_, ?_, ?_⟩
    all_goals norm_num [clockOrbit] <;> linarith
  · norm_num [clockOrbit]

/-- Exact global profile ML, rather than a fixed-parameter likelihood comparison. -/
theorem clock_fit_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤ orbitLogScore a b c d
      (clockFit a b c d 0) (clockFit a b c d 1) (clockFit a b c d 2) := by
  unfold clockFit
  split_ifs with hba hu hlast hfirst
  · simpa [clockOrbit] using unpooled_fit_optimal ha hb hc hd ht hA hB hC hQt
  · have hh : 2 * b ≤ c + d := by linarith
    simpa [clockOrbit] using last_pool_optimal ha hb hc hd ht hh hA hB hC hCB hQt
  · have ha1 : a ≤ 1 / 4 := by linarith
    have hab1 : a + b ≤ 1 / 2 := by linarith
    simpa [clockOrbit] using uniform_pool_optimal ha hb hc hd ht ha1 hab1 hA hB hC hBA hCB hQt
  · have hab : a ≤ b := by linarith
    simpa [clockOrbit] using first_pool_optimal ha hb hc hd ht hab hA hB hC hBA hQt
  · have ha1 : a ≤ 1 / 4 := by linarith
    have hab1 : a + b ≤ 1 / 2 := by linarith
    simpa [clockOrbit] using uniform_pool_optimal ha hb hc hd ht ha1 hab1 hA hB hC hBA hCB hQt

/-- A maximal mixed orbit selects a true global profile-ML maximizer. No
comparison of transcendental log scores or large rational powers is needed. -/
theorem maximal_orbit_is_global_ml {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hbc : c ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a c b d A B C ≤ orbitLogScore a b c d
      (clockFit a b c d 0) (clockFit a b c d 1) (clockFit a b c d 2) := by
  have hdom := cfn_likelihood_dominance a b c d A B C hbc hC hCB
  exact hdom.trans (clock_fit_optimal ha hb hc hd ht hA hB hC hBA hCB hQt)

theorem orbit_tests_positive_iff (a b c d : ℝ) :
    (∀ j, 0 < orbitTest a b c d j) ↔ MLGood a b c d := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    have h₄ := h 4
    norm_num [orbitTest] at h₀ h₁ h₂ h₃ h₄
    exact ⟨by linarith, by linarith, by linarith, h₃, h₄⟩
  · rintro ⟨hab, hbc, hbd, hc, hd⟩ j
    fin_cases j <;> norm_num [orbitTest] <;> linarith

theorem orbit_test_weighted_sum {L : Type*} [Fintype L]
    (w a b c d : L → ℝ) (j : Fin 5) :
    orbitTest (∑ l, w l * a l) (∑ l, w l * b l)
      (∑ l, w l * c l) (∑ l, w l * d l) j =
        ∑ l, w l * orbitTest (a l) (b l) (c l) (d l) j := by
  fin_cases j <;> simp [orbitTest, mul_sub, Finset.sum_sub_distrib]

/-- Five locus tests cover every failure of the positive-data global-ML neighborhood,
simultaneously over an arbitrary finite set of species triples. -/
theorem simultaneous_ml_error_bound {Ω L J : Type*}
    [MeasurableSpace Ω] [Fintype L] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b c d : J → L → Ω → ℝ) (w : L → ℝ) (gamma : ℝ)
    (hi : ∀ j k, iIndepFun (fun l ω => orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k) μ)
    (hm : ∀ j k l, AEMeasurable (fun ω => orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k) μ)
    (hb : ∀ j k l, ∀ᵐ ω ∂μ, orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k ∈ Set.Icc (-1 : ℝ) 1)
    (hg : 0 ≤ gamma)
    (hmean : ∀ j k, gamma ≤ ∑ l, w l * (∫ ω, orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k ∂μ)) :
    μ.real {ω | ∃ j, ¬ MLGood (∑ l, w l * a j l ω) (∑ l, w l * b j l ω)
      (∑ l, w l * c j l ω) (∑ l, w l * d j l ω)} ≤
        (5 * Fintype.card J : ℝ) * Real.exp (-gamma ^ 2 / (2 * ∑ l, w l ^ 2)) := by
  classical
  let X : (J × Fin 5) → L → Ω → ℝ :=
    fun z l ω => orbitTest (a z.1 l ω) (b z.1 l ω) (c z.1 l ω) (d z.1 l ω) z.2
  have h := simultaneous_repaired_error_bound
    (μ := μ) X (fun _ => w) (fun _ => gamma)
    (fun z => hi z.1 z.2) (fun z => hm z.1 z.2) (fun z => hb z.1 z.2)
    (fun _ => hg) (fun z => hmean z.1 z.2)
  have hsub : {ω | ∃ j, ¬ MLGood (∑ l, w l * a j l ω) (∑ l, w l * b j l ω)
      (∑ l, w l * c j l ω) (∑ l, w l * d j l ω)} ⊆
      {ω | ∃ z : J × Fin 5, (∑ l, w l * X z l ω) ≤ 0} := by
    rintro ω ⟨j, hbad⟩
    by_contra hn
    apply hbad
    apply (orbit_tests_positive_iff _ _ _ _).mp
    intro k
    rw [orbit_test_weighted_sum]
    exact lt_of_not_ge (fun hk => hn ⟨(j, k), hk⟩)
  refine (measureReal_mono hsub).trans ?_
  convert h using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem equal_locus_squared_weights {m : ℕ} (hm : 0 < m) :
    (∑ _l : Fin m, ((1 : ℝ) / m) ^ 2) = 1 / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm']

theorem equal_locus_exponent {m : ℕ} (hm : 0 < m) (gamma : ℝ) :
    -gamma ^ 2 / (2 * ∑ _l : Fin m, ((1 : ℝ) / m) ^ 2) =
      -(m : ℝ) * gamma ^ 2 / 2 := by
  rw [equal_locus_squared_weights hm]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hm']
  <;> ring

end MultiplicityBalance
