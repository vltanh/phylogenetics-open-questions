import LocalHitOdds.Defs

open scoped BigOperators

namespace LocalHitOdds

theorem null_normalized {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    HasSum (fun xy : List A × List B => nullMass s xy.1 xy.2) 1 := by
  sorry

theorem gap_run_series (length opening extension : ℝ) (hn : 0 ≤ length * extension)
    (h : length * extension < 1) :
    HasSum (fun k : ℕ => (length * opening) * (length * extension)^k)
      (length * opening / (1 - length * extension)) := by
  sorry

theorem gap_run_cutoff (length opening extension : ℝ) (hstart : 0 < length * opening)
    (hstep : 0 ≤ length * extension) :
    Summable (fun k : ℕ => (length * opening) * (length * extension)^k) ↔
      length * extension < 1 := by
  sorry

theorem core_mass_from_matches (r d : ℝ) (hn : 0 ≤ r * d) (h : r * d < 1) :
    HasSum (fun k : ℕ => r * (r * d)^k) (r / (1 - r * d)) := by
  sorry

theorem core_count_cutoff (v : ℝ) (hn : 0 ≤ v) :
    Summable (fun k : ℕ => v^k) ↔ v < 1 := by
  sorry

theorem single_count_normalizer (v : ℝ) :
    ∑ k : Fin 2, v ^ (k : ℕ) = 1 + v := by
  sorry

theorem multiple_count_sum (v : ℝ) (hn : 0 ≤ v) (h : v < 1) :
    HasSum (fun k : ℕ => v^k) (1 / (1 - v)) := by
  sorry

theorem multiple_count_normalizer (v : ℝ) (hn : 0 ≤ v) (h : v < 1) :
    HasSum (fun k : ℕ => (1 - v) * v^k) 1 := by
  sorry

theorem multi_parameter_cutoff {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B)
    (rpos : 0 < matchMass s) (outer : 0 < s.theta * spacerMass s)
    (hx : s.alpha * s.extX < 1) (hy : s.eta * s.extY < 1) :
    (FiniteCore s ∧ hitMass s < 1) ↔
      matchMass s * (gapFactor s + s.theta * spacerMass s) < 1 := by
  sorry

theorem match_shift_mass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (u c : ℝ) :
    matchMass (shift s u c) = matchMass s * u ^ (-c) := by
  sorry

theorem score_shift_cutoff (effectiveMass u c : ℝ)
    (hp : 0 < effectiveMass) (hu : 1 < u) :
    effectiveMass * u ^ (-c) < 1 ↔ Real.log effectiveMass / Real.log u < c := by
  sorry

theorem empty_path_mass {A B : Type*} (s : Parameters A B)
    (x : List A) (y : List B) (multi : Bool) :
    markedMass s multi ((x, y), []) = nullMass s x y := by
  sorry

theorem generator_path_ratio {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (ha : s.alpha < 1) (he : s.eta < 1)
    (hK : 0 < totalCoreMass s) (multi : Bool) (a : Outcome A B) :
    generatorMass s multi a =
      markedMass s multi a * (if multi then 1 - hitMass s else (1 + hitMass s)⁻¹) := by
  sorry

theorem finite_score_empty_x {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (n : ℕ) :
    finiteScore s multi w 0 n = 1 := by
  sorry

theorem finite_score_empty_y {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (m : ℕ) :
    finiteScore s multi w m 0 = 1 := by
  sorry

theorem finite_single_target {A B : Type*} [Fintype B] (s : Parameters A B)
    (multi : Bool) (x : Fin 1 → A) (hq : (∑ b, s.q b) = 1) :
    (∑ y : Fin 1 → B, lettersMass s.q y * finiteScore s multi (observed s x y) 1 1) =
      finiteScore s multi (queryAverage s x) 1 1 := by
  sorry

theorem finite_single_pair {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B)
    (multi : Bool) (hp : (∑ a, s.p a) = 1) (hq : (∑ b, s.q b) = 1) :
    (∑ x : Fin 1 → A, ∑ y : Fin 1 → B,
      lettersMass s.p x * lettersMass s.q y * finiteScore s multi (observed s x y) 1 1) =
      finiteScore s multi (averageMatch s) 1 1 := by
  sorry

end LocalHitOdds
