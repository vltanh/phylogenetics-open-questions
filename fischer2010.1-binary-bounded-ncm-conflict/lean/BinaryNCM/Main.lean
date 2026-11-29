module

public import BinaryNCM.Parsimony
public import BinaryNCM.Bounds

/-! # Strict global disagreement between bounded binary NCM likelihood and parsimony

Every theorem concerns the actual Markov likelihood and all 26 five-taxon topologies.
This is a source-reviewed proof draft; no compiler or kernel-audit result is claimed.
-/

@[expose] public section
namespace BinaryNCM

open scoped BigOperators

set_option maxHeartbeats 0

theorem cross_factor (u : ℝ) : crossValue u = u * cherryValue u := by
  unfold crossValue cherryValue
  ring

theorem singleton_factor (u : ℝ) : singletonValue u = crossValue u * boost u := by
  unfold singletonValue crossValue boost
  ring

/-- The amplification ratio, without division or a positivity side condition. -/
theorem alternative_factorization (u : ℝ) (B : ℕ) :
    alternativeLower u B = baseLikelihood u B * (u * boost u ^ (2 * B + 1)) := by
  simp only [alternativeLower, baseLikelihood, singleton_factor, mul_pow, pow_succ]
  simp only [cross_factor]
  ring

theorem baseLikelihood_positive {u : ℝ} (hu : 0 < u) (B : ℕ) :
    0 < baseLikelihood u B := by
  unfold baseLikelihood cherryValue crossValue
  positivity

/-- Theorem 1(d): a non-MP topology strictly beats the unique global MP topology. -/
theorem competitor_beats_mp {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    profile u B 0 < profile u B 1 := by
  have hb := baseLikelihood_positive hu B
  have hstrict : baseLikelihood u B < alternativeLower u B := by
    rw [alternative_factorization]
    simpa using mul_lt_mul_of_pos_left hgain hb
  rw [base_likelihood hu.le hh B]
  exact hstrict.trans_le (alternative_likelihood_lower hu.le hh B)

/-- Theorem 1(e): there is no topology that is simultaneously MP and ML. -/
theorem strict_global_conflict {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) (t : Topology) :
    IsMP B t → ¬ IsML u B t := by
  intro hmp hml
  have ht := (unique_mp B t).mp hmp
  subst t
  exact (not_le_of_gt (competitor_beats_mp hu hh B hgain)) (hml 1)

theorem exists_ml (u : ℝ) (B : ℕ) : ∃ t : Topology, IsML u B t := by
  classical
  obtain ⟨t, _, ht⟩ := (Finset.univ : Finset Topology).exists_max_image
    (profile u B) Finset.univ_nonempty
  exact ⟨t, fun s => ht s (Finset.mem_univ s)⟩

/-- The nonempty set of global likelihood maximizers lies outside the MP set. -/
theorem exists_nonparsimony_ml {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    ∃ t : Topology, IsML u B t ∧ ¬ IsMP B t := by
  obtain ⟨t, ht⟩ := exists_ml u B
  exact ⟨t, ht, fun hm => strict_global_conflict hu hh B hgain t hm ht⟩

/-- Bernoulli's inequality, included to make the existence of an integer amplifier explicit. -/
theorem bernoulli_power {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, pow_succ]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hm := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ r)
      have hs := mul_nonneg hn (sq_nonneg (r - 1))
      nlinarith

/-- Corollary 2(a): every positive cap with boost greater than one admits an amplifier. -/
theorem amplifier_exists {u : ℝ} (hu : 0 < u) (hr : 1 < boost u) :
    ∃ B : ℕ, 1 < u * boost u ^ (2 * B + 1) := by
  have hp : 0 < u * (boost u - 1) := mul_pos hu (sub_pos.mpr hr)
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / (u * (boost u - 1)))
  have hlarge : 1 < (B : ℝ) * (u * (boost u - 1)) :=
    (div_lt_iff₀ hp).mp hB
  have hpow := bernoulli_power hr.le (2 * B + 1)
  have hn : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have hm : 1 + (B : ℝ) * (boost u - 1) ≤
      1 + ((2 * B + 1 : ℕ) : ℝ) * (boost u - 1) := by
    have hn' : (B : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hr.le)) 1
  have hm' := mul_le_mul_of_nonneg_left (hm.trans hpow) hu.le
  refine ⟨B, ?_⟩
  nlinarith

/-- Corollary 2(b): strict global disagreement for every cap below the five-taxon threshold. -/
theorem conflict_for_every_low_cap {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (hr : 1 < boost u) :
    ∃ B : ℕ, (∀ t : Topology, IsMP B t ↔ t = 0) ∧
      (∀ t : Topology, IsMP B t → ¬ IsML u B t) ∧
      ∃ t : Topology, IsML u B t := by
  obtain ⟨B, hB⟩ := amplifier_exists hu hr
  exact ⟨B, unique_mp B, strict_global_conflict hu hh B hB, exists_ml u B⟩

/-- Corollary 3(a): an exact eight-site witness at cap 1/8. -/
theorem eight_site_conflict :
    (∀ t : Topology, IsMP 2 t ↔ t = 0) ∧
    dataScore 2 0 = 12 ∧ dataScore 2 1 = 13 ∧
    (∀ t : Topology, IsMP 2 t → ¬ IsML (1 / 8) 2 t) ∧
    ∃ t : Topology, IsML (1 / 8) 2 t := by
  have hg : (1 : ℝ) < (1 / 8) * boost (1 / 8) ^ (2 * 2 + 1) := by
    norm_num [boost]
  refine ⟨unique_mp 2, ?_, ?_, ?_, exists_ml (1 / 8) 2⟩
  · norm_num [base_score]
  · norm_num [alternative_score]
  · exact strict_global_conflict (by norm_num) (by norm_num) 2 hg

/-- Corollary 3(b): an exact 20-site witness at cap 1/4. -/
theorem twenty_site_conflict :
    (∀ t : Topology, IsMP 6 t ↔ t = 0) ∧
    dataScore 6 0 = 32 ∧ dataScore 6 1 = 33 ∧
    (∀ t : Topology, IsMP 6 t → ¬ IsML (1 / 4) 6 t) ∧
    ∃ t : Topology, IsML (1 / 4) 6 t := by
  have hg : (1 : ℝ) < (1 / 4) * boost (1 / 4) ^ (2 * 6 + 1) := by
    norm_num [boost]
  refine ⟨unique_mp 6, ?_, ?_, ?_, exists_ml (1 / 4) 6⟩
  · norm_num [base_score]
  · norm_num [alternative_score]
  · exact strict_global_conflict (by norm_num) (by norm_num) 6 hg

end BinaryNCM
