import SequenceRebirth.BinomialDefs

noncomputable section
open scoped BigOperators

namespace SequenceRebirth

theorem deletionDrift_partial_sum (death : ℝ) (mass : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, deletionDrift death mass n) = death * N * mass N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold deletionDrift
      push_cast
      ring

theorem prescribedHazard_balance {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa : ℝ) :
    deletionDrift death mass n + kappa * mass n -
      mass n * prescribedHazard death kappa mass n = 0 := by
  unfold deletionDrift prescribedHazard
  field_simp [hm]
  <;> ring

theorem prescribedHazard_unique {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa q : ℝ) :
    deletionDrift death mass n + kappa * mass n - mass n * q = 0 ↔
      q = prescribedHazard death kappa mass n := by
  have h := prescribedHazard_balance hm death kappa
  constructor
  · intro hq
    have he : mass n * (q - prescribedHazard death kappa mass n) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)
  · intro hq
    simpa [hq] using h

theorem zero_mass_forces_successor_zero {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa q : ℝ) (n : ℕ)
    (hzero : mass n = 0)
    (hbalance : deletionDrift death mass n + kappa * mass n - mass n * q = 0) :
    mass (n + 1) = 0 := by
  have hcoef : death * ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  simp only [deletionDrift, hzero, mul_zero, zero_mul, sub_zero, add_zero] at hbalance
  exact (mul_eq_zero.mp hbalance).resolve_left hcoef

theorem terminal_rate_lower_bound {death kappa : ℝ} (mass q : ℕ → ℝ) (M : ℕ)
    (hpos : 0 < mass M) (htop : mass (M + 1) = 0) (hq : 0 ≤ q M)
    (hbalance : deletionDrift death mass M + kappa * mass M - mass M * q M = 0) :
    death * M ≤ kappa := by
  simp only [deletionDrift, htop, mul_zero, zero_sub] at hbalance
  have hmul : 0 ≤ mass M * q M := mul_nonneg (le_of_lt hpos) hq
  nlinarith

theorem prescribedHazard_nonneg {death kappa : ℝ} (hd : 0 ≤ death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M n : ℕ)
    (hn : n ≤ M) (hk : death * M ≤ kappa) :
    0 ≤ prescribedHazard death kappa mass n := by
  have hn' : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hfirst : 0 ≤ kappa - death * n := by nlinarith
  have hmn := hm n
  have hmnext := hm (n + 1)
  have hlast : 0 ≤ death * (n + 1) * mass (n + 1) / mass n := by positivity
  exact add_nonneg hfirst hlast

/-- Complete finite-support feasibility: zero masses cannot have positive successors. -/
theorem finite_target_feasibility {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (L : ℕ)
    (htop : mass (L + 1) = 0) :
    (∃ kappa : ℝ, ∃ q : ℕ → ℝ, 0 ≤ kappa ∧
      (∀ n ≤ L, 0 ≤ q n) ∧
      (∀ n ≤ L, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
    (∀ n < L, mass n = 0 → mass (n + 1) = 0) := by
  constructor
  · rintro ⟨kappa, q, hk, hq, hb⟩ n hn hz
    exact zero_mass_forces_successor_zero hd mass kappa (q n) n hz (hb n (le_of_lt hn))
  · intro hclosed
    refine ⟨death * L, prescribedHazard death (death * L) mass, by positivity, ?_, ?_⟩
    · intro n hn
      exact prescribedHazard_nonneg (le_of_lt hd) mass hm L n hn le_rfl
    · intro n hn
      by_cases hz : mass n = 0
      · have hnext : mass (n + 1) = 0 := by
          by_cases he : n = L
          · simpa [he] using htop
          · exact hclosed n (lt_of_le_of_ne hn he) hz
        simp [deletionDrift, hz, hnext]
      · exact prescribedHazard_balance hz death (death * L)

/-- On a positive initial segment the sharp minimum mean killing rate is death*M. -/
theorem finite_rate_fibre {death kappa : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M : ℕ)
    (hpos : ∀ n ≤ M, 0 < mass n) (htop : mass (M + 1) = 0) :
    (∃ q : ℕ → ℝ, (∀ n ≤ M, 0 ≤ q n) ∧
      (∀ n ≤ M, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
      death * M ≤ kappa := by
  constructor
  · rintro ⟨q, hq, hb⟩
    exact terminal_rate_lower_bound mass q M (hpos M le_rfl) htop (hq M le_rfl) (hb M le_rfl)
  · intro hk
    refine ⟨prescribedHazard death kappa mass, ?_, ?_⟩
    · intro n hn
      exact prescribedHazard_nonneg (le_of_lt hd) mass hm M n hn hk
    · intro n hn
      exact prescribedHazard_balance (ne_of_gt (hpos n hn)) death kappa

theorem mean_rebirth_rate (death kappa : ℝ) (mass q : ℕ → ℝ) (L : ℕ)
    (htop : mass (L + 1) = 0)
    (hnorm : ∑ n ∈ Finset.range (L + 1), mass n = 1)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * q n = 0) :
    (∑ n ∈ Finset.range (L + 1), mass n * q n) = kappa := by
  have he : (∑ n ∈ Finset.range (L + 1), mass n * q n) =
      (∑ n ∈ Finset.range (L + 1), deletionDrift death mass n) +
      kappa * ∑ n ∈ Finset.range (L + 1), mass n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have h := hbalance n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    linarith
  rw [he, deletionDrift_partial_sum, htop, mul_zero, hnorm]
  ring

theorem constant_clock_obstruction {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa : ℝ) (L : ℕ)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * kappa = 0) :
    ∀ n ≤ L, 0 < n → mass n = 0 := by
  intro n
  induction n with
  | zero => intro hn hz; omega
  | succ n ih =>
    intro hn hz
    have h := hbalance n (by omega)
    have hprev : death * n * mass n = 0 := by
      by_cases he : n = 0
      · simp [he]
      · rw [ih (by omega) (by omega)]
        ring
    have hmul : death * ((n : ℝ) + 1) * mass (n + 1) = 0 := by
      unfold deletionDrift at h
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (by positivity))

end SequenceRebirth
