module

public import MissingGG.Defs

@[expose] public section
namespace MissingGG
open scoped BigOperators

variable {Ω Λ J : Type*} [Fintype Ω] [Fintype Λ] [Fintype J]

theorem expect_const (P : Law Ω) (a : ℝ) : P.expect (fun _ => a) = a := by
  simp [Law.expect, ← Finset.sum_mul, P.total]

theorem expect_add (P : Law Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp [Law.expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : Law Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp [Law.expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_left (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  simp only [Law.expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expect_mul_right (P : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    P.expect (fun ω => f ω * c) = P.expect f * c := by
  simp only [Law.expect, Finset.sum_mul, mul_assoc]

theorem expect_sum (P : Law Ω) (f : Ω → J → ℝ) :
    P.expect (fun ω => ∑ j, f ω j) = ∑ j, P.expect (fun ω => f ω j) := by
  simp only [Law.expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_nonneg (P : Law Ω) (X : Ω → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (j : J) : 0 ≤ mean P X j := by
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (P.nonneg ω) (hX ω j))

theorem mean_sum (P : Law Ω) (X : Ω → J → ℝ) (n : ℝ)
    (hX : ∀ ω, ∑ j, X ω j = n) : ∑ j, mean P X j = n := by
  change (∑ j, P.expect (fun ω => X ω j)) = n
  rw [← expect_sum]
  simp_rw [hX]
  exact expect_const P n

theorem shifted_mean (P : Law Ω) (f : Ω → ℝ) (ε : ℝ) :
    P.expect (fun ω => f ω + ε) = P.expect f + ε := by
  rw [expect_add, expect_const]

/-- The scalar log-sum gap, including x=0 and a>0. -/
theorem scalar_gap_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ h x - x * Real.log a - x + a := by
  by_cases hz : x = 0
  · simp [hz, h, le_of_lt ha]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hdiv : 0 ≤ x / a := div_nonneg hx (le_of_lt ha)
  have hi := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log hdiv) (le_of_lt ha)
  rw [Real.log_div hz (ne_of_gt ha)] at hi
  have hd : a * (x / a) = x := by field_simp [ne_of_gt ha]
  simp only [mul_sub, mul_one, ← mul_assoc, hd] at hi
  unfold h
  nlinarith

theorem scalar_gap_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hne : x ≠ a) :
    0 < h x - x * Real.log a - x + a := by
  by_cases hz : x = 0
  · simpa [hz, h] using ha
  have hdiv : 0 ≤ x / a := div_nonneg hx (le_of_lt ha)
  have hne1 : x / a ≠ 1 := by
    intro he
    apply hne
    exact (div_eq_one_iff_eq (ne_of_gt ha)).mp he
  have hi := mul_lt_mul_of_pos_left (Real.self_sub_one_lt_mul_log hdiv hne1) ha
  rw [Real.log_div hz (ne_of_gt ha)] at hi
  have hd : a * (x / a) = x := by field_simp [ne_of_gt ha]
  simp only [mul_sub, mul_one, ← mul_assoc, hd] at hi
  unfold h
  nlinarith

theorem scalar_gap_nonneg_admissible {x a : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hs : 0 < x → 0 < a) :
    0 ≤ h x - x * Real.log a - x + a := by
  by_cases ha0 : a = 0
  · have hx0 : x = 0 := by
      by_contra hh
      have := hs (lt_of_le_of_ne hx (Ne.symm hh))
      simpa [ha0] using this
    simp [ha0, hx0, h]
  · exact scalar_gap_nonneg hx (lt_of_le_of_ne ha (Ne.symm ha0))

theorem divergence_nonneg (u a : J → ℝ)
    (hu : ∀ j, 0 ≤ u j) (ha : Admissible u a)
    (hmass : ∑ j, u j = ∑ j, a j) : 0 ≤ divergence u a := by
  have hg : 0 ≤ ∑ j, (h (u j) - u j * Real.log (a j) - u j + a j) :=
    Finset.sum_nonneg (fun j _ => scalar_gap_nonneg_admissible (hu j) (ha.1 j) (ha.2 j))
  simpa [divergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmass] using hg

theorem divergence_eq_zero_iff (u a : J → ℝ)
    (hu : ∀ j, 0 ≤ u j) (ha : Admissible u a)
    (hmass : ∑ j, u j = ∑ j, a j) : divergence u a = 0 ↔ u = a := by
  classical
  constructor
  · intro hd
    have hsum : (∑ j, (h (u j) - u j * Real.log (a j) - u j + a j)) = 0 := by
      simpa [divergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmass] using hd
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset J)) =>
        scalar_gap_nonneg_admissible (hu j) (ha.1 j) (ha.2 j))).mp hsum
    funext j
    by_contra hne
    by_cases ha0 : a j = 0
    · have hxpos : 0 < u j := lt_of_le_of_ne (hu j) (by simpa [ha0] using Ne.symm hne)
      have := ha.2 j hxpos
      simpa [ha0] using this
    · have hs := scalar_gap_pos (hu j) (lt_of_le_of_ne (ha.1 j) (Ne.symm ha0)) hne
      have he := each j (Finset.mem_univ j)
      linarith
  · rintro rfl
    simp [divergence, h]

theorem scalar_jensen_nonneg (P : Law Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect (fun ω => h (f ω)) - h (P.expect f) := by
  have hj := Real.convexOn_mul_log.map_sum_le
    (t := Finset.univ) (w := P.weight) (p := f)
    (fun ω _ => P.nonneg ω) P.total (fun ω _ => hf ω)
  simpa [h, Law.expect, smul_eq_mul] using sub_nonneg.mpr hj

theorem scalar_jensen_zero_iff (P : Law Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) :
    P.expect (fun ω => h (f ω)) - h (P.expect f) = 0 ↔
      ∀ ω η, P.weight ω ≠ 0 → P.weight η ≠ 0 → f ω = f η := by
  have hj := Real.strictConvexOn_mul_log.map_sum_eq_iff_of_nonneg
    (t := Finset.univ) (w := P.weight) (p := f)
    (fun ω _ => P.nonneg ω) P.total (fun ω _ => hf ω)
  constructor
  · intro he ω η hw hη
    have he' : h (P.expect f) = P.expect (fun v => h (f v)) :=
      (sub_eq_zero.mp he).symm
    have he'' := hj.mp (by simpa [Law.expect,h,smul_eq_mul] using he')
    exact he'' (Finset.mem_univ ω) hw (Finset.mem_univ η) hη
  · intro hc
    apply sub_eq_zero.mpr
    symm
    have he := hj.mpr (by
      intro ω _ hw η _ hη
      exact hc ω η hw hη)
    simpa [Law.expect,h,smul_eq_mul] using he

theorem jensen_gap_as_sum (P : Law Ω) (X : Ω → J → ℝ) (ε : ℝ) :
    jensenGap P X ε = ∑ j,
      (P.expect (fun ω => h (X ω j + ε)) - h (P.expect (fun ω => X ω j + ε))) := by
  unfold jensenGap entropyMoment entropy
  rw [expect_sum]
  simp_rw [shifted_mean]
  simp only [mean, Finset.sum_sub_distrib]

theorem jensen_gap_nonneg (P : Law Ω) (X : Ω → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ jensenGap P X ε := by
  rw [jensen_gap_as_sum]
  exact Finset.sum_nonneg (fun j _ =>
    scalar_jensen_nonneg P (fun ω => X ω j + ε) (fun ω => add_nonneg (hX ω j) hε))

theorem jensen_gap_zero_iff (P : Law Ω) (X : Ω → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (ε : ℝ) (hε : 0 ≤ ε) :
    jensenGap P X ε = 0 ↔ ConstantOnSupport P X := by
  classical
  rw [jensen_gap_as_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset J)) =>
      scalar_jensen_nonneg P (fun ω => X ω j + ε) (fun ω => add_nonneg (hX ω j) hε))]
  constructor
  · intro he ω η hw hη
    funext j
    have hj := (scalar_jensen_zero_iff P (fun v => X v j + ε)
      (fun v => add_nonneg (hX v j) hε)).mp (he j (Finset.mem_univ j)) ω η hw hη
    linarith
  · intro hc j _
    apply (scalar_jensen_zero_iff P (fun v => X v j + ε)
      (fun v => add_nonneg (hX v j) hε)).mpr
    intro ω η hw hη
    rw [hc ω η hw hη]

end MissingGG
