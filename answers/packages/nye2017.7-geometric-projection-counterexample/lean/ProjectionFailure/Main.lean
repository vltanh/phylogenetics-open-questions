import ProjectionFailure.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ProjectionFailure

theorem geo_valid (p q : Point) (hp : Valid p) (hq : Valid q)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : Valid (geo p q s) := by
  by_cases hpage : p.page = q.page
  · simpa [Valid, geo, hpage] using
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hp) (mul_nonneg hs hq)
  · by_cases hrad : 0 ≤ (1 - s) * p.radius - s * q.radius
    · simpa [Valid, geo, hpage, hrad] using hrad
    · simpa [Valid, geo, hpage, hrad] using
        neg_nonneg.mpr (le_of_lt (lt_of_not_ge hrad))

theorem geo_distance_left (p q : Point) (s : ℝ) :
    sqDist p (geo p q s) = s ^ 2 * sqDist p q := by
  by_cases hp : p.page = q.page
  · simp [geo, sqDist, hp]
    <;> ring
  · simp only [geo, if_neg hp]
    split_ifs
    all_goals simp [sqDist, hp, Ne.symm hp] <;> ring

theorem geo_distance_right (p q : Point) (s : ℝ) :
    sqDist (geo p q s) q = (1 - s) ^ 2 * sqDist p q := by
  by_cases hp : p.page = q.page
  · simp [geo, sqDist, hp]
    <;> ring
  · simp only [geo, if_neg hp]
    split_ifs
    all_goals simp [sqDist, hp, Ne.symm hp] <;> ring

theorem stem_valid (R q : ℝ) (hq : OnStem R q) : Valid (stem R q) := by
  exact sub_nonneg.mpr hq.2

theorem stem_parameter_le_one (R q : ℝ) (hq : OnStem R q) : q ≤ 1 := by
  have h := mul_nonneg (sq_nonneg R) hq.1
  nlinarith [hq.2]

theorem coefficient_pos (R : ℝ) : 0 < coefficient R := by
  unfold coefficient
  exact add_pos_of_nonneg_of_pos (sq_nonneg R)
    (sq_pos_of_pos (by positivity : 0 < R ^ 2 + 1))

theorem target_stem_distance (R q : ℝ) :
    sqDist (target R) (stem R q) = errorPolynomial R q := by
  simp [sqDist, target, stem, errorPolynomial, coefficient]
  <;> ring

theorem stem_vertex_distance (R q : ℝ) :
    sqDist (stem R q) (vertex R 0) = coefficient R * q ^ 2 := by
  simp [sqDist, stem, vertex, coefficient]
  <;> ring

theorem target_midpoint_distance (R : ℝ) :
    sqDist (target R) (midpoint R) = 4 := by
  norm_num [sqDist, target, midpoint]

theorem target_vertex_distance (R : ℝ) :
    sqDist (target R) (vertex R 0) = R ^ 2 + 1 := by
  norm_num [sqDist, target, vertex]

theorem geo_toward_zero (R q s : ℝ) :
    geo (stem R q) (vertex R 0) s = stem R ((1 - s) * q) := by
  simp [geo, stem, vertex]
  <;> ring_nf <;> simp

theorem stem_on_perimeter (R q : ℝ) (hq : OnStem R q) :
    OnPerimeter R (stem R q) := by
  refine ⟨0, 1, q, hq.1, stem_parameter_le_one R q hq, ?_⟩
  have hr : q * R ^ 2 ≤ 1 - q := by nlinarith [hq.2]
  simp [geo, vertex, stem, hr]
  <;> ring_nf <;> simp

theorem other_candidate_distance (R q s : ℝ) (i : Fin 3) (hi : i ≠ 0) :
    sqDist (target R) (geo (stem R q) (vertex R i) s) =
      errorPolynomial R (q + s * (1 - q)) := by
  simp only [vertex, if_neg hi, geo, stem]
  simp only [if_neg (Ne.symm hi)]
  split_ifs
  all_goals simp [sqDist, target, hi, Ne.symm hi, errorPolynomial, coefficient] <;> ring

theorem zero_candidate_distance (R q s : ℝ) :
    sqDist (target R) (geo (stem R q) (vertex R 0) s) =
      errorPolynomial R ((1 - s) * q) := by
  rw [geo_toward_zero, target_stem_distance]

theorem errorPolynomial_strict (R a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    errorPolynomial R a < errorPolynomial R b := by
  have hb : 0 ≤ b := le_trans ha (le_of_lt hab)
  have hc : 0 ≤ coefficient R := le_of_lt (coefficient_pos R)
  have hp := mul_nonneg hc (show 0 ≤ b ^ 2 - a ^ 2 by nlinarith)
  unfold errorPolynomial
  nlinarith

/-- Exactly one candidate is selected, for every positive step of size at most one. -/
theorem greedy_next_iff (R q s : ℝ) (hq : OnStem R q)
    (hs : 0 < s) (hs1 : s ≤ 1) (y : Point) :
    GreedyNext R (stem R q) s y ↔ y = stem R ((1 - s) * q) := by
  have ha : 0 ≤ (1 - s) * q := mul_nonneg (sub_nonneg.mpr hs1) hq.1
  have hab : (1 - s) * q < q + s * (1 - q) := by nlinarith
  have hlt := errorPolynomial_strict R ((1 - s) * q) (q + s * (1 - q)) ha hab
  constructor
  · rintro ⟨i, hy, hmin⟩
    by_cases hi : i = 0
    · subst i
      exact hy.trans (geo_toward_zero R q s)
    · have hh := hmin 0
      rw [hy, other_candidate_distance R q s i hi, zero_candidate_distance] at hh
      exact False.elim (not_le_of_gt hlt hh)
  · intro hy
    refine ⟨0, ?_, ?_⟩
    · rw [geo_toward_zero]
      exact hy
    · intro j
      by_cases hj : j = 0
      · subst j
        rw [hy, geo_toward_zero]
      · rw [hy, target_stem_distance, other_candidate_distance R q s j hj]
        exact le_of_lt hlt

theorem stem_update_valid (R q s : ℝ) (hq : OnStem R q)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : OnStem R ((1 - s) * q) := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hs1) hq.1
  · have hm := mul_nonneg (show 0 ≤ R ^ 2 + 1 by positivity) (mul_nonneg hs hq.1)
    nlinarith [hq.2]

private theorem divided_stem (R q : ℝ) (hq : OnStem R q) (n : ℕ) :
    OnStem R (q / ((n : ℝ) + 1)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · exact div_nonneg hq.1 (le_of_lt hd)
  · have hh : ((R ^ 2 + 1) * q) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [hq.2]
    simpa only [mul_div_assoc] using hh

theorem run_formula (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    x n = stem R (q / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simpa using hx0
  | succ n ih =>
    have hstep := hrun n
    rw [ih] at hstep
    have hs : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hs1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
      linarith
    rw [(greedy_next_iff R _ _ (divided_stem R q hq n) hs hs1 _)] at hstep
    rw [hstep]
    congr 1
    have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hd1, hd2]
    <;> ring

theorem explicit_run (R q : ℝ) (hq : OnStem R q) :
    GreedyRun R (fun n => stem R (q / ((n : ℝ) + 1))) := by
  intro n
  have hs : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hs1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  apply (greedy_next_iff R _ _ (divided_stem R q hq n) hs hs1 _).mpr
  apply congrArg (stem R)
  have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hd1, hd2]
  <;> ring

theorem run_distance (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    sqDist (x n) (vertex R 0) =
      coefficient R * q ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  rw [run_formula R q hq x hx0 hrun n, stem_vertex_distance]
  simp only [div_pow, mul_div_assoc]

theorem run_converges (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) :
    ConvergesSquared x (vertex R 0) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (coefficient R * q ^ 2 / ε + 1)
  refine ⟨N, ?_⟩
  intro n hn
  rw [run_distance R q hq x hx0 hrun n]
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnat : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  apply (div_lt_iff₀ hd).mpr
  have hbig : coefficient R * q ^ 2 / ε < ((n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ)]
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hbig

theorem run_error_lower_bound (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    R ^ 2 + 1 ≤ sqDist (target R) (x n) := by
  rw [run_formula R q hq x hx0 hrun n, target_stem_distance]
  have hp := mul_nonneg (le_of_lt (coefficient_pos R))
    (sq_nonneg (q / ((n : ℝ) + 1)))
  have hq0 : 0 ≤ q / ((n : ℝ) + 1) :=
    div_nonneg hq.1 (by positivity)
  unfold errorPolynomial
  linarith

/-- A bona fide locus witness, with nonnegative weights summing to one. -/
theorem midpoint_in_locus (R : ℝ) : InLocus R (midpoint R) := by
  let w : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  refine ⟨w, ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_succ]
  · constructor
    · norm_num [Valid, midpoint]
    · rintro ⟨u, r, j⟩ hr
      have hr0 : 0 ≤ r := hr
      have hcross := mul_nonneg hr0 (sq_nonneg R)
      fin_cases j
      all_goals
        simp [objective, w, Fin.sum_univ_succ, sqDist, midpoint, vertex]
        <;> nlinarith [sq_nonneg (u - R), sq_nonneg r]

private theorem weight_sum_three (w : Fin 3 → ℝ) (hw : IsWeights w) :
    w 0 + w 1 + w 2 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hw.2

/-- Interior means on page zero must lie on the common initial stem. -/
theorem mean_page_zero (R : ℝ) (w : Fin 3 → ℝ) (hw : IsWeights w)
    (u r : ℝ) (hr : 0 < r) (hm : IsMean R w ⟨u, r, 0⟩) :
    u = R * (w 1 + w 2) ∧ r = 1 - (R ^ 2 + 1) * (w 1 + w 2) := by
  have hwSum := weight_sum_three w hw
  let q := w 1 + w 2
  let a := 1 - (R ^ 2 + 1) * q
  have hq : 0 ≤ q := add_nonneg (hw.1 1) (hw.1 2)
  have expand (x t : ℝ) : objective R w ⟨x, t, 0⟩ =
      (x - R * q) ^ 2 + t ^ 2 - 2 * a * t +
      (R ^ 2 * q - (R * q) ^ 2 + w 0 + q * R ^ 4) := by
    have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
    simp only [objective, Fin.sum_univ_succ]
    simp [sqDist, vertex]
    rw [hw0]
    dsimp [q, a]
    ring
  have hrad := hm.2 ⟨u, 0, 0⟩ (le_refl 0)
  rw [expand u r, expand u 0] at hrad
  have ha : 0 < a := by
    by_contra h
    have har := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (le_of_lt hr)
    nlinarith [sq_pos_of_pos hr]
  have hbest := hm.2 ⟨R * q, a, 0⟩ (le_of_lt ha)
  rw [expand u r, expand (R * q) a] at hbest
  have hx : u - R * q = 0 := by
    have hs : (u - R * q) ^ 2 = 0 := by nlinarith [sq_nonneg (r - a)]
    exact (sq_eq_zero_iff).mp hs
  have hy : r - a = 0 := by
    have hs : (r - a) ^ 2 = 0 := by nlinarith [sq_nonneg (u - R * q)]
    exact (sq_eq_zero_iff).mp hs
  constructor <;> dsimp [q, a] at * <;> linarith

theorem projection_lower_bound (R : ℝ) (hR : 2 ≤ R) (p : Point)
    (hp : InLocus R p) : 4 ≤ sqDist (target R) p := by
  rcases hp with ⟨w, hw, hm⟩
  rcases p with ⟨u, r, j⟩
  have hr : 0 ≤ r := hm.1
  by_cases hj : j = 0
  · subst j
    by_cases hr0 : r = 0
    · subst r
      simp [sqDist, target]
      <;> nlinarith [sq_nonneg (R - u)]
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      obtain ⟨hu, hr'⟩ := mean_page_zero R w hw u r hrp hm
      have hq : 0 ≤ w 1 + w 2 := add_nonneg (hw.1 1) (hw.1 2)
      have hp0 := mul_nonneg (le_of_lt (coefficient_pos R)) (sq_nonneg (w 1 + w 2))
      have he : sqDist (target R) ⟨u, r, 0⟩ = errorPolynomial R (w 1 + w 2) := by
        rw [hu, hr']
        exact target_stem_distance R (w 1 + w 2)
      rw [he]
      unfold errorPolynomial
      nlinarith [sq_nonneg (R - 2)]
  · simp [sqDist, target, Ne.symm hj]
    <;> nlinarith [sq_nonneg (R - u), sq_nonneg r]

theorem midpoint_is_projection (R : ℝ) (hR : 2 ≤ R) :
    IsProjection R (midpoint R) := by
  refine ⟨midpoint_in_locus R, ?_⟩
  intro p hp
  rw [target_midpoint_distance]
  exact projection_lower_bound R hR p hp

theorem constant_bad_run (R : ℝ) : GreedyRun R (fun _ => vertex R 0) := by
  have h0 : OnStem R 0 := by constructor <;> norm_num
  have hx := explicit_run R 0 h0
  simpa [stem, vertex] using hx

theorem arbitrarily_bad_projection (K : ℝ) (hK : 0 ≤ K) :
    ∃ R : ℝ, 2 ≤ R ∧
      GreedyRun R (fun _ => vertex R 0) ∧
      IsProjection R (midpoint R) ∧
      K * sqDist (target R) (midpoint R) < sqDist (target R) (vertex R 0) := by
  refine ⟨2 + 2 * K, by linarith, constant_bad_run _,
    midpoint_is_projection _ (by linarith), ?_⟩
  rw [target_midpoint_distance, target_vertex_distance]
  nlinarith [sq_nonneg K]

end ProjectionFailure
