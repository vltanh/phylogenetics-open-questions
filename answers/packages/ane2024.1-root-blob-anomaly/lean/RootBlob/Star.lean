module

public import RootBlob.StarDefs
public import RootBlob.QuartetAverage

@[expose] public section

noncomputable section
open scoped BigOperators

namespace RootBlob

variable {ι : Type*} [Fintype ι]

theorem double_product (a b : ι → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem energy_eq (r g d : ι → ℝ) :
    energy r g d = selfMoment r g + selfMoment r d - 2 * crossMoment r g d := by
  unfold energy selfMoment crossMoment
  calc
    (∑ i, r i * (g i - d i) ^ 2) =
        ∑ i, (r i * (g i) ^ 2 + r i * (d i) ^ 2 - 2 * (r i * g i * d i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem wedge_eq (r g d : ι → ℝ) :
    wedge r g d = 2 *
      (selfMoment r g * selfMoment r d - (crossMoment r g d) ^ 2) := by
  have ht (i j : ι) : r i * r j * (g i * d j - g j * d i) ^ 2 =
      (r i * (g i) ^ 2) * (r j * (d j) ^ 2) +
      (r i * (d i) ^ 2) * (r j * (g j) ^ 2) -
      2 * ((r i * g i * d i) * (r j * g j * d j)) := by ring
  calc
    wedge r g d =
        (∑ i, ∑ j, (r i * (g i) ^ 2) * (r j * (d j) ^ 2)) +
        (∑ i, ∑ j, (r i * (d i) ^ 2) * (r j * (g j) ^ 2)) -
        2 * (∑ i, ∑ j, (r i * g i * d i) * (r j * g j * d j)) := by
      unfold wedge
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [double_product, double_product, double_product]
      unfold selfMoment crossMoment
      ring

theorem row_sum (g d : ι → ℝ) (hg : ∑ i, g i = 1) (hd : ∑ i, d i = 1)
    (i : ι) : (∑ j, (g i * d j - g j * d i)) = g i - d i := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hg, hd]
  ring

/-- `lem:allocation` The wedge allocation sum equals the star formula. -/
theorem allocationCF_eq_starCF (r g d : ι → ℝ)
    (hg : ∑ i, g i = 1) (hd : ∑ i, d i = 1) :
    allocationCF r g d = starCF r g d := by
  unfold allocationCF
  simp_rw [row_sum g d hg hd]
  rw [wedge_eq]
  unfold starCF energy
  ring

/-- `thm:certificate` The excess splits into a weighted energy and a square. -/
theorem certificate_identity (r g d : ι → ℝ) :
    starCF r g d - 1 / 3 = (2 / 3) *
      ((1 - selfMoment r g) * energy r g d +
        (crossMoment r g d - selfMoment r g) ^ 2) := by
  unfold starCF
  simp only [energy_eq]
  ring

theorem energy_nonneg (r g d : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ energy r g d := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (sq_nonneg (g i - d i)))

theorem selfMoment_le_one (r g : ι → ℝ) (hr : ∀ i, r i ≤ 1)
    (hg : probabilityVector g) : selfMoment r g ≤ 1 := by
  classical
  have hgi (i : ι) : g i ≤ 1 := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hg.1 j)
      (Finset.mem_univ i)
    simpa [hg.2] using h
  calc
    selfMoment r g ≤ ∑ i, g i := by
      apply Finset.sum_le_sum
      intro i hi
      have hsq : (g i) ^ 2 ≤ g i := by nlinarith [hg.1 i, hgi i]
      have hmul := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (g i))
      nlinarith
    _ = 1 := hg.2

/-- `thm:certificate` Dropping the square gives a moment lower bound. -/
theorem starCF_lower_bound (r g d : ι → ℝ) :
    1 / 3 + (2 / 3) * (1 - selfMoment r g) * energy r g d ≤ starCF r g d := by
  have h := certificate_identity r g d
  have hs := sq_nonneg (crossMoment r g d - selfMoment r g)
  nlinarith

/-- No limit on the number of attachments, and no strictly positive lower bound on edge lengths. -/
theorem starCF_nonanomalous (r g d : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hg : probabilityVector g) :
    1 / 3 ≤ starCF r g d := by
  have hA := selfMoment_le_one r g hr1 hg
  have hL := energy_nonneg r g d hr0
  have hp := mul_nonneg (sub_nonneg.mpr hA) hL
  have hs := sq_nonneg (crossMoment r g d - selfMoment r g)
  have h := certificate_identity r g d
  nlinarith

/-- `thm:certificate` The allocation probability is at least one third. -/
theorem allocationCF_nonanomalous (r g d : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hg : probabilityVector g) (hd : probabilityVector d) :
    1 / 3 ≤ allocationCF r g d := by
  rw [allocationCF_eq_starCF r g d hg.2 hd.2]
  exact starCF_nonanomalous r g d hr0 hr1 hg

/-- `thm:certificate` Positive energy and self-moment below one imply strictness. -/
theorem starCF_strict (r g d : ι → ℝ)
    (hA : selfMoment r g < 1) (hL : 0 < energy r g d) :
    1 / 3 < starCF r g d := by
  have hp := mul_pos (sub_pos.mpr hA) hL
  have hs := sq_nonneg (crossMoment r g d - selfMoment r g)
  have h := certificate_identity r g d
  nlinarith

/-- `thm:certificate` Identical exit laws give equality. -/
theorem identical_exits (r g : ι → ℝ) : starCF r g g = 1 / 3 := by
  have hC : crossMoment r g g = selfMoment r g := by
    unfold crossMoment selfMoment
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp [starCF, energy, hC, pow_two]

/-- `cor:mix` Finite averaging preserves the one-third bound. -/
theorem mixture_nonanomalous {κ : Type*} [Fintype κ] (w q : κ → ℝ)
    (hw : probabilityVector w) (hq : ∀ k, 1 / 3 ≤ q k) :
    1 / 3 ≤ ∑ k, w k * q k := by
  calc
    (1 : ℝ) / 3 = (∑ k, w k) * (1 / 3) := by rw [hw.2]; ring
    _ = ∑ k, w k * (1 / 3) := by rw [Finset.sum_mul]
    _ ≤ ∑ k, w k * q k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hq k) (hw.1 k))

/-- `cor:mix` Finite averaging preserves a pointwise comparison. -/
theorem coupling_monotone {κ : Type*} [Fintype κ] (w base target : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ k, base k ≤ target k) :
    (∑ k, w k * base k) ≤ ∑ k, w k * target k := by
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (hw k))

end RootBlob
