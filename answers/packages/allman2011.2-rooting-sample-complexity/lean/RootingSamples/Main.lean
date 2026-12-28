import RootingSamples.Cells
import RootingSamples.FiniteTesting

open scoped BigOperators

namespace RootingSamples

theorem affinity_bounds {X Y r : ℝ} (h : Valid X Y r) :
    1 - Signal X Y r / 24 ≤ Affinity (leftLaw X Y r) (rightLaw X Y r) ∧
    Affinity (leftLaw X Y r) (rightLaw X Y r) ≤ 1 - Signal X Y r / 108 := by
  rw [exact_affinity h]
  have hd := deficit_bounds h
  constructor <;> linarith

/-- Main lower bound: no randomized estimator using all `m` full unrooted quintets can beat it. -/
theorem root_sample_lower {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Signal X Y r / 24) ^ (2 * m) / 4 ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  have hs := signal_bounds h
  have hb := affinity_bounds h
  have hbase : 0 ≤ 1 - Signal X Y r / 24 := by linarith
  have hpow := pow_le_pow_left₀ hbase hb.1 (2 * m)
  have hlower := sample_all_tests_lower (left_distribution h) (right_distribution h) m t ht
  exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans hlower

/-- Main matching upper bound for the two candidate roots, including exact tie randomization. -/
theorem root_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  have hpow := pow_le_pow_left₀ (affinity_nonneg (p := leftLaw X Y r)
    (q := rightLaw X Y r)) (affinity_bounds h).2 m
  apply le_trans _ (div_le_div_of_nonneg_right hpow (by norm_num))
  exact (sample_likelihood_bounds (left_distribution h) (right_distribution h)
    rootSwap rootSwap_twice (fun i => rfl) m).2

/-- The displayed test is minimax: every randomized competitor has at least its worst error. -/
theorem root_likelihood_minimax {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  rw [symmetric_likelihood_minimax (sampleSwap rootSwap m)
    (sample_swap_twice rootSwap rootSwap_twice m)
    (sample_exchange (p := leftLaw X Y r) (q := rightLaw X Y r) rootSwap (fun i => rfl) m)]
  exact all_tests_lower (sample_distribution (left_distribution h) m)
    (sample_distribution (right_distribution h) m) ht

/-- The open positive branch-length family lies in the algebraic parameter domain. -/
theorem branch_parameters_valid {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Valid (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) := by
  refine ⟨Real.exp_pos _, ?_, Real.exp_pos _, ?_, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · have he : Real.exp (-6 * z) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  · have he := Real.exp_pos (-6 * z)
    linarith

theorem signal_in_branch_lengths (x y z : ℝ) :
    Signal (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) =
      Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 := by
  unfold Signal
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  norm_num
  <;> ring

/-- Direct statement in the coalescent branch lengths, with every observation retained. -/
theorem positive_branch_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 24) ^ (2 * m) / 4 ≤
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m) t := by
  have h := root_sample_lower (branch_parameters_valid hx hy hz) m t ht
  rwa [signal_in_branch_lengths] at h

theorem positive_branch_upper {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) :
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (likelihoodTest
        (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
        (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)) ≤
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 108) ^ m / 2 := by
  have h := root_sample_upper (branch_parameters_valid hx hy hz) m
  rwa [signal_in_branch_lengths] at h

/-- The elementary logarithmic conversion used to interpret the sample order. -/
theorem negative_log_bounds {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  have hb : 0 < 1 - u := by linarith
  have hl := Real.log_le_sub_one_of_pos hb
  have hh := Real.one_sub_inv_le_log_of_pos hb
  have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [ne_of_gt hb]
    <;> ring
  constructor <;> linarith

theorem necessary_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t)
    (herr : WorstError (sampleLaw (leftLaw X Y r) m)
      (sampleLaw (rightLaw X Y r) m) t ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 24)) ≤ (m : ℝ) := by
  have hs := signal_bounds h
  have hb : 0 < 1 - Signal X Y r / 24 := by linarith
  have hb1 : 1 - Signal X Y r / 24 < 1 := by linarith
  have hden : 0 < -2 * Real.log (1 - Signal X Y r / 24) := by
    have hh := Real.log_neg hb hb1
    linarith
  have hpower : (1 - Signal X Y r / 24) ^ (2 * m) ≤ 4 * η := by
    have hh := root_sample_lower h m t ht
    linarith
  have hlog := (Real.log_le_log_iff (pow_pos hb _) (by positivity : 0 < 4 * η)).mpr hpower
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hlog
  apply (div_le_iff₀ hden).mpr
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one]
  nlinarith

theorem sufficient_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ)
    (hm : Real.log (1 / (2 * η)) / (-Real.log (1 - Signal X Y r / 108)) ≤ (m : ℝ)) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤ η := by
  have hs := signal_bounds h
  have hb : 0 < 1 - Signal X Y r / 108 := by linarith
  have hb1 : 1 - Signal X Y r / 108 < 1 := by linarith
  have hden : 0 < -Real.log (1 - Signal X Y r / 108) :=
    neg_pos.mpr (Real.log_neg hb hb1)
  have hlog := (div_le_iff₀ hden).mp hm
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one] at hlog
  have hpower : (1 - Signal X Y r / 108) ^ m ≤ 2 * η := by
    apply (Real.log_le_log_iff (pow_pos hb _) (by positivity : 0 < 2 * η)).mp
    rw [Real.log_pow]
    nlinarith
  have hh := root_sample_upper h m
  linarith

end RootingSamples
