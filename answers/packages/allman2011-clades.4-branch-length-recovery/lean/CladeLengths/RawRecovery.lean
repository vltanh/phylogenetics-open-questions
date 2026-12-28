import CladeLengths.Defs

/-!
Finite-coordinate recovery from signed subset slopes.  This module contains no
probabilistic or differential assumption: the local slope hypotheses are proved
for the concrete Kingman/Bernoulli model in CoordinateSlopes.lean.
-/

namespace CladeLengths
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coordinate_mix_update (S : Finset ι) (j : ι) (x y : ι → ℝ) :
    coordinateMix (insert j S) x y =
      Function.update (coordinateMix S x y) j (x j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [coordinateMix]
  · simp [coordinateMix, hk]

theorem coordinate_mix_cube (S : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∀ i, 0 ≤ coordinateMix S x y i ∧ coordinateMix S x y i ≤ 1 := by
  intro i
  by_cases hi : i ∈ S
  · simpa [coordinateMix, hi] using hx i
  · simpa [coordinateMix, hi] using hy i

/-- A finite telescope permits the coordinates to be replaced in any order. -/
theorem finite_coordinate_comparison (F : (ι → ℝ) → ℝ) (x y d : ι → ℝ)
    (hstep : ∀ (S : Finset ι) (j : ι), j ∉ S →
      d j ≤ F (Function.update (coordinateMix S x y) j (x j)) -
        F (coordinateMix S x y)) :
    (∑ j, d j) ≤ F x - F y := by
  classical
  have telescope : ∀ S : Finset ι,
      (∑ j ∈ S, d j) ≤ F (coordinateMix S x y) - F y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [show coordinateMix ∅ x y = y from funext (fun i => by simp [coordinateMix])]
      simp
    | @insert j S hj ih =>
      have hs := hstep S j hj
      rw [← coordinate_mix_update] at hs
      rw [Finset.sum_insert hj]
      linarith
  have hfull : coordinateMix univ x y = x := funext (fun i => by simp [coordinateMix])
  simpa only [hfull] using telescope univ

theorem subset_coordinate_comparison (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (I : Finset ι)
    (hI : ∀ i ∈ I, y i ≤ x i) (hO : ∀ i ∉ I, x i ≤ y i) :
    c * (∑ i ∈ I, (x i - y i)) ≤
      (∑ i ∈ I, f x i) - (∑ i ∈ I, f y i) := by
  classical
  let F : (ι → ℝ) → ℝ := fun z => ∑ i ∈ I, f z i
  let d : ι → ℝ := fun i => if i ∈ I then c * (x i - y i) else 0
  have hstep (S : Finset ι) (j : ι) (hj : j ∉ S) :
      d j ≤ F (Function.update (coordinateMix S x y) j (x j)) -
        F (coordinateMix S x y) := by
    let z := coordinateMix S x y
    have hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1 := coordinate_mix_cube S x y hx hy
    have hzy : Function.update z j (y j) = z := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [z, coordinateMix, hj]
      · simp [hk]
    by_cases hji : j ∈ I
    · have h := hinc I j z hz (y j) (x j) (hy j).1 (hI j hji) (hx j).2 hji
      rw [hzy] at h
      simpa [d, F, z, hji] using h
    · have h := hdec I j z hz (x j) (y j) (hx j).1 (hO j hji) (hy j).2 hji
      rw [hzy] at h
      have h' : 0 ≤ F (Function.update z j (x j)) - F z := by
        dsimp [F]
        linarith
      simpa [d, z, hji] using h'
  have h := finite_coordinate_comparison F x y d hstep
  have hsum : (∑ i, d i) = c * ∑ i ∈ I, (x i - y i) := by
    simp only [d, Finset.mul_sum]
    rw [← Finset.sum_filter]
    simp
  rw [hsum] at h
  exact h

/-- The sign partition of the parameter difference converts all subset
comparisons into one global inverse Lipschitz estimate. -/
theorem subset_slopes_l1_inverse (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    c * (∑ i, |x i - y i|) ≤ ∑ i, |f x i - f y i| := by
  classical
  let I : Finset ι := univ.filter (fun i => y i ≤ x i)
  have hI (i : ι) (hi : i ∈ I) : y i ≤ x i := (mem_filter.mp hi).2
  have hO (i : ι) (hi : i ∉ I) : x i ≤ y i := by
    have hn : ¬ y i ≤ x i := by
      intro h
      exact hi (by simp [I, h])
    exact (lt_of_not_ge hn).le
  have hJ (i : ι) (hi : i ∈ Iᶜ) : x i ≤ y i :=
    hO i (by simpa using hi)
  have hJO (i : ι) (hi : i ∉ Iᶜ) : y i ≤ x i :=
    hI i (by simpa using hi)
  have hpos := subset_coordinate_comparison f c hinc hdec x y hx hy I hI hO
  have hneg := subset_coordinate_comparison f c hinc hdec y x hy hx Iᶜ hJ hJO
  have input_split :
      (∑ i ∈ I, (x i - y i)) + (∑ i ∈ Iᶜ, (y i - x i)) =
        ∑ i, |x i - y i| := by
    rw [← Finset.sum_add_sum_compl I (fun i => |x i - y i|)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      exact (abs_of_nonneg (sub_nonneg.mpr (hI i hi))).symm
    · apply sum_congr rfl
      intro i hi
      rw [abs_of_nonpos (sub_nonpos.mpr (hJ i hi))]
      ring
  have output_pos :
      (∑ i ∈ I, f x i) - (∑ i ∈ I, f y i) ≤
        ∑ i ∈ I, |f x i - f y i| := by
    rw [← sum_sub_distrib]
    exact sum_le_sum (fun i _ => le_abs_self (f x i - f y i))
  have output_neg :
      (∑ i ∈ Iᶜ, f y i) - (∑ i ∈ Iᶜ, f x i) ≤
        ∑ i ∈ Iᶜ, |f x i - f y i| := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have h := neg_le_abs (f x i - f y i)
    linarith
  calc
    c * (∑ i, |x i - y i|) =
        c * (∑ i ∈ I, (x i - y i)) + c * (∑ i ∈ Iᶜ, (y i - x i)) := by
      rw [← input_split, mul_add]
    _ ≤ ((∑ i ∈ I, f x i) - (∑ i ∈ I, f y i)) +
        ((∑ i ∈ Iᶜ, f y i) - (∑ i ∈ Iᶜ, f x i)) := add_le_add hpos hneg
    _ ≤ (∑ i ∈ I, |f x i - f y i|) +
        (∑ i ∈ Iᶜ, |f x i - f y i|) := add_le_add output_pos output_neg
    _ = ∑ i, |f x i - f y i| := Finset.sum_add_sum_compl I _

theorem subset_slopes_injective (f : (ι → ℝ) → ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (heq : f x = f y) : x = y := by
  classical
  have hbound := subset_slopes_l1_inverse f c hinc hdec x y hx hy
  have hzero : (∑ i, |f x i - f y i|) = 0 := by simp [heq]
  have hnonneg : 0 ≤ ∑ i, |x i - y i| := sum_nonneg (fun i _ => abs_nonneg _)
  have hsum : (∑ i, |x i - y i|) = 0 := by
    rw [hzero] at hbound
    nlinarith
  have heach := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i - y i))).mp hsum
  funext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (heach i (mem_univ i)))

end

end CladeLengths
