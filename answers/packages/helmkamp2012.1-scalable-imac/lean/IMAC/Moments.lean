module
public import IMAC.Defs

@[expose] public section
namespace IMAC
open scoped BigOperators

lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

theorem tagged_first_exact (k : ℕ) : taggedFirst k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [taggedFirst, ih]
      have h := ne_of_gt (rate_pos (k+1))
      field_simp [h]
      <;> ring

theorem tagged_second_exact (k : ℕ) : taggedSecond k = 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [taggedSecond, tagged_first_exact, ih]
      have h := ne_of_gt (rate_pos (k+1))
      field_simp [h]
      <;> ring

theorem root_cross_moments : sharedRoot = 4/3 ∧ disjointRoot = 11/9 := by
  norm_num [sharedRoot, disjointRoot]

theorem tagged_shared_exact (k : ℕ) : taggedShared k = 4/3 := by
  induction k with
  | zero => exact root_cross_moments.1
  | succ k ih =>
      rw [taggedShared, ih]
      have h := ne_of_gt (rate_pos (k+2))
      field_simp [h]
      <;> ring

theorem tagged_disjoint_exact (k : ℕ) : taggedDisjoint k = 11/9 := by
  induction k with
  | zero => exact root_cross_moments.2
  | succ k ih =>
      rw [taggedDisjoint, tagged_shared_exact, ih]
      have h := ne_of_gt (rate_pos (k+3))
      field_simp [h]
      <;> ring

theorem shared_moment_formula (x : ℝ) : sharedMoment x = 2-2*x/3 := by
  norm_num [sharedMoment, sharedRoot]
  <;> ring

theorem disjoint_moment_formula (x : ℝ) :
    disjointMoment x = 2-4*x/3+5*x^2/9 := by
  norm_num [disjointMoment, sharedRoot, disjointRoot]
  <;> ring

lemma pair_kernel_row {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (x : ℝ) (i : A × B) :
    (∑ j : A × B, pairKernel x i j) =
      (Fintype.card A : ℝ)*(Fintype.card B : ℝ)*disjointMoment x +
      (sharedMoment x-disjointMoment x)*
        ((Fintype.card A : ℝ)+(Fintype.card B : ℝ)) +
      (2-2*sharedMoment x+disjointMoment x) := by
  have hcross (a : A) :
      (∑ b : B, if i.1 = a then (if i.2 = b then (1 : ℝ) else 0) else 0) =
        if i.1 = a then 1 else 0 := by
    by_cases ha : i.1 = a <;> simp [ha]
  have hleft (a : A) :
      (∑ _b : B, if i.1 = a then (1 : ℝ) else 0) =
        if i.1 = a then (Fintype.card B : ℝ) else 0 := by
    by_cases ha : i.1 = a <;> simp [ha]
  simp only [pairKernel, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, hleft]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  <;> ring

theorem pair_kernel_sum (a b : ℕ) (x : ℝ) :
    (∑ i : Fin (a+1) × Fin (b+1),
      ∑ j : Fin (a+1) × Fin (b+1), pairKernel x i j) =
      (((a : ℝ)+1)*((b : ℝ)+1))*momentNumerator a b x := by
  simp_rw [pair_kernel_row]
  simp [Fintype.card_prod, momentNumerator]
  <;> ring

theorem locus_second_formula (a b : ℕ) (x : ℝ) :
    locusSecond a b x =
      (2+((a : ℝ)+(b : ℝ))*(2-2*x/3)+
        (a : ℝ)*(b : ℝ)*(2-4*x/3+5*x^2/9)) /
        (((a : ℝ)+1)*((b : ℝ)+1)) := by
  simp only [locusSecond, momentNumerator, shared_moment_formula,
    disjoint_moment_formula]

/-- Uniform finite variance control, independent of the allele counts. -/
theorem locus_second_le_two (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    locusSecond a b x ≤ 2 := by
  have hab : 0 ≤ (a : ℝ)*(b : ℝ) := by positivity
  have hs : sharedMoment x ≤ 2 := by rw [shared_moment_formula]; linarith
  have hd : disjointMoment x ≤ 2 := by
    rw [disjoint_moment_formula]
    have hx2 : x^2 ≤ x := by nlinarith
    nlinarith
  unfold locusSecond momentNumerator
  apply (div_le_iff₀ (by positivity)).2
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (a : ℝ)+(b : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd hab
  nlinarith

/-- At zero divergence, even infinitely many alleles do not remove the
locus-to-locus variation. The displayed correction terms are exact. -/
theorem zero_divergence_variance (a b : ℕ) :
    locusSecond a b 1 - 1 =
      2/9 + (((a : ℝ)+(b : ℝ))/9+7/9) /
        (((a : ℝ)+1)*((b : ℝ)+1)) := by
  rw [locus_second_formula]
  have ha : (a : ℝ)+1 ≠ 0 := by positivity
  have hb : (b : ℝ)+1 ≠ 0 := by positivity
  field_simp [ha, hb]
  <;> ring
end IMAC
