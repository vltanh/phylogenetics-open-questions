import Mathlib

/-!
# Stability from a realizing cycle cover

This file is an algebraic component of the reconstruction theorem. The main
development supplies its hypotheses by constructing a balanced cycle cover of
the literal tree: its product is the square of the Fourier coordinate, and
every edge of the cover has pair coordinate at least that Fourier coordinate.

The proofs are source-reviewed drafts. No compilation or kernel check is claimed.
-/

open scoped BigOperators

namespace BalancedCycles

/-- One-sided sharp estimate from one realizing cover. The square-product and
coordinate-dominance assumptions are proved for the constructed cover in the
tree development; they are not assumptions about an unconstructed optimizer. -/
theorem realizing_cover_stability_one_sided
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (Q R δ : ℝ)
    (hs : 2 ≤ s.card) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, Q ≤ a i)
    (hab : ∀ i ∈ s, a i - δ ≤ b i)
    (hprodA : (∏ i ∈ s, a i) = Q ^ 2)
    (hprodB : (∏ i ∈ s, b i) ≤ R ^ 2) :
    Q - R ≤ (s.card : ℝ) / 2 * δ := by
  have hsR : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
  have hp : (1 : ℝ) ≤ (s.card : ℝ) / 2 := by linarith
  by_cases hlarge : Q ≤ δ
  · have hscale : δ ≤ (s.card : ℝ) / 2 * δ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hδ]
    linarith
  have hsmall : δ < Q := lt_of_not_ge hlarge
  have hQpos : 0 < Q := lt_of_le_of_lt hδ hsmall
  have hQne : Q ≠ 0 := ne_of_gt hQpos
  let u : ℝ := 1 - δ / Q
  have hratio0 : 0 ≤ δ / Q := div_nonneg hδ hQ
  have hratio1 : δ / Q < 1 := (div_lt_one hQpos).2 hsmall
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hscaled : ∀ i ∈ s, a i * u ≤ b i := by
    intro i hi
    have hmul := mul_le_mul_of_nonneg_right (ha i hi) hratio0
    have hcancel : Q * (δ / Q) = δ := by field_simp [hQne]
    rw [hcancel] at hmul
    dsimp [u]
    nlinarith [hab i hi]
  have hproduct : Q ^ 2 * u ^ s.card ≤ R ^ 2 := by
    calc
      Q ^ 2 * u ^ s.card = ∏ i ∈ s, a i * u := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hprodA]
      _ ≤ ∏ i ∈ s, b i :=
        Finset.prod_le_prod₀
          (fun i hi => mul_nonneg (hQ.trans (ha i hi)) hu) hscaled
      _ ≤ R ^ 2 := hprodB
  have hrpowSq : (u ^ ((s.card : ℝ) / 2)) ^ (2 : ℕ) = u ^ s.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    have hexp : (s.card : ℝ) / 2 * (2 : ℝ) = (s.card : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hroot0 : 0 ≤ Q * u ^ ((s.card : ℝ) / 2) :=
    mul_nonneg hQ (Real.rpow_nonneg hu _)
  have hroot : Q * u ^ ((s.card : ℝ) / 2) ≤ R := by
    have hsq : (Q * u ^ ((s.card : ℝ) / 2)) ^ (2 : ℕ) ≤ R ^ 2 := by
      rw [mul_pow, hrpowSq]
      exact hproduct
    nlinarith
  have hbase : (-1 : ℝ) ≤ -(δ / Q) := by linarith
  have hbern : 1 - (s.card : ℝ) / 2 * (δ / Q) ≤
      u ^ ((s.card : ℝ) / 2) := by
    simpa only [u, mul_neg, sub_eq_add_neg] using
      (Real.one_add_mul_self_le_rpow_one_add
        (s := -(δ / Q)) hbase (p := (s.card : ℝ) / 2) hp)
  have hfinal := mul_le_mul_of_nonneg_left hbern hQ
  have hcancel : Q * (1 - (s.card : ℝ) / 2 * (δ / Q)) =
      Q - (s.card : ℝ) / 2 * δ := by
    field_simp [hQne]
    <;> ring
  rw [hcancel] at hfinal
  linarith

/-- Using a realizing cover for each of the two trees gives the sharp
two-sided estimate. The two covers need not coincide. -/
theorem realizing_covers_stability
    {ι : Type*} (s : Finset ι) (a b c d : ι → ℝ) (Q R δ : ℝ)
    (hs : 2 ≤ s.card) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, Q ≤ a i) (hc : ∀ i ∈ s, R ≤ c i)
    (hab : ∀ i ∈ s, a i - δ ≤ b i)
    (hcd : ∀ i ∈ s, c i - δ ≤ d i)
    (hprodA : (∏ i ∈ s, a i) = Q ^ 2)
    (hprodB : (∏ i ∈ s, b i) ≤ R ^ 2)
    (hprodC : (∏ i ∈ s, c i) = R ^ 2)
    (hprodD : (∏ i ∈ s, d i) ≤ Q ^ 2) :
    |Q - R| ≤ (s.card : ℝ) / 2 * δ := by
  have hforward := realizing_cover_stability_one_sided s a b Q R δ
    hs hQ hR hδ ha hab hprodA hprodB
  have hbackward := realizing_cover_stability_one_sided s c d R Q δ
    hs hR hQ hδ hc hcd hprodC hprodD
  exact abs_le.mpr ⟨by linarith, hforward⟩

end BalancedCycles
