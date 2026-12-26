import StarMoments.Polygon

namespace StarMoments

/-- The entire zero-fourth-moment face is the segment from cardinality 0 to 3. -/
theorem flat_iff {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    FlatFeasible n x ↔ 0 ≤ x ∧ pairCount n * x ≤ 6 := by
  constructor
  · intro h
    have hs := projection_halfspaces hn h
    have hP := pair_pos n (by omega)
    have hl := hs.2.2.2.2 3 (by omega) (by omega)
    norm_num [edgeSlope, edgeOffset] at hl
    refine ⟨?_, by linarith⟩
    exact (mul_nonneg_iff_of_pos_left hP).1 hs.1
  · rintro ⟨hx, hbound⟩
    apply certificate_projection
    refine {
      m := 3, lower := by omega, upper := by omega,
      a := pairCount n * x / 6, b := 0,
      a_nonneg := div_nonneg (mul_nonneg (pair_nonneg n) hx) (by norm_num),
      b_nonneg := le_rfl, total_le := ?_, pair_eq := ?_, four_eq := ?_ }
    · linarith
    · norm_num [pairCount]
    · norm_num [fourCount]

lemma hidden_denominator_pos {n : ℕ} (hn : 6 ≤ n) :
    0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

theorem hidden_parameter_positive {n : ℕ} (hn : 6 ≤ n) : 0 < hiddenParameter n := by
  exact div_pos (by norm_num) (hidden_denominator_pos hn)

/-- Every explicit Walsh-density numerator in the family is strictly positive,
even without using the parity or integrality of a spin sum. -/
theorem hidden_density_positive {n : ℕ} (hn : 6 ≤ n) (s : ℝ) :
    0 < densityNumerator n (hiddenParameter n) s := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := hidden_denominator_pos hn
  have hx := hidden_parameter_positive hn
  have hden : 3 * (n : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    nlinarith [sq_nonneg ((n : ℝ) - 6)]
  have hsmall : (n : ℝ) * hiddenParameter n / 2 < 1 := by
    unfold hiddenParameter
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).2
    nlinarith
  have hsq : 0 ≤ hiddenParameter n * s ^ 2 / 2 := by positivity
  unfold densityNumerator
  linarith

/-- The n-taxon full profile is outside the star-mixture polytope. -/
theorem hidden_full_infeasible {n : ℕ} (hn : 6 ≤ n) :
    ¬ FlatFeasible n (hiddenParameter n) := by
  rw [flat_iff (by omega)]
  intro hfeas
  have hd := hidden_denominator_pos hn
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound := hfeas.2
  unfold hiddenParameter at hbound
  rw [← mul_div_assoc] at hbound
  have hcross := (div_le_iff₀ hd).1 hbound
  unfold pairCount at hcross
  nlinarith

/-- Every proper marginal with at least four leaves passes the exact projected test.
The full-star module handles triples by active triples and smaller orders separately. -/
theorem hidden_proper_feasible {n k : ℕ} (hn : 6 ≤ n) (hk : 4 ≤ k) (hkn : k < n) :
    FlatFeasible k (hiddenParameter n) := by
  rw [flat_iff hk]
  refine ⟨(hidden_parameter_positive hn).le, ?_⟩
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hkr : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : pairCount k ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    unfold pairCount
    nlinarith
  have hd := hidden_denominator_pos hn
  unfold hiddenParameter
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  nlinarith

/-- There is no fixed finite marginal order that detects all failures. -/
theorem arbitrarily_large_local_obstruction (K : ℕ) :
    ∃ n : ℕ, K < n ∧ 6 ≤ n ∧
      (∀ s : ℝ, 0 < densityNumerator n (hiddenParameter n) s) ∧
      (∀ k : ℕ, 4 ≤ k → k < n → FlatFeasible k (hiddenParameter n)) ∧
      ¬ FlatFeasible n (hiddenParameter n) := by
  refine ⟨max K 5 + 1, by omega, by omega, ?_, ?_, ?_⟩
  · exact hidden_density_positive (by omega)
  · intro k hk hkn
    exact hidden_proper_feasible (by omega) hk hkn
  · exact hidden_full_infeasible (by omega)

theorem quartet_accepts_quintet_witness : NormalizedProjection 4 (2 / 5 : ℝ) 0 := by
  rw [normalized_four]
  norm_num

theorem quintet_rejects_witness : ¬ NormalizedProjection 5 (2 / 5 : ℝ) 0 := by
  rw [normalized_five]
  norm_num

/-- A violation remains a rigorous nonmembership certificate under certified errors. -/
theorem robust_nonmembership {n : ℕ} (hn : 4 ≤ n)
    (X Y X' Y' eX eY : ℝ)
    (hX : |X' - X| ≤ eX) (hY : |Y' - Y| ≤ eY)
    (hgap : 4 * eX + eY < 4 * X - Y - 24) :
    ¬ InProjection n X' Y' := by
  intro h
  have hline := (projection_halfspaces hn h).2.2.2.2 3 (by omega) (by omega)
  norm_num [edgeSlope, edgeOffset] at hline
  have hXlower := (abs_le.mp hX).1
  have hYupper := (abs_le.mp hY).2
  linarith

set_option maxRecDepth 4096 in
/-- A strictly positive, normalized distribution on the actual 32 site patterns. -/
theorem five_mass_probability :
    (∀ z : Fin 5 → Bool, 0 < fiveMass z) ∧
      (∑ z : Fin 5 → Bool, fiveMass z) = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Exact finite Fourier check. This statement has no sampled or floating arithmetic. -/
theorem five_moments_exact :
    ∀ A : Finset (Fin 5), fiveMoment A =
      if A = ∅ then 1 else if A.card = 2 then 2 / 5 else 0 := by
  decide +kernel

end StarMoments
