import AffiliationMoments.Basic

namespace AffiliationMoments
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def kernel (t : ℝ) (i j : ι) : ℝ :=
  (if i = j then 1 else 0) - t

private theorem kernel_symm (t : ℝ) (i j : ι) : kernel t i j = kernel t j i := by
  by_cases hij : i = j
  · subst j; rfl
  · simp [kernel, hij, Ne.symm hij]

private theorem kernel_sum_left (t : ℝ) (i : ι) (f : ι → ℝ) :
    (∑ j, kernel t i j * f j) = f i - t * ∑ j, f j := by
  classical
  simp [kernel, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem kernel_sum (t : ℝ) (i : ι) :
    (∑ j, kernel t i j) = 1 - (Fintype.card ι : ℝ) * t := by
  classical
  simp [kernel, Finset.sum_sub_distrib]

private theorem kernel_comp (t : ℝ) (ht : (Fintype.card ι : ℝ) * t = 1)
    (i k : ι) : (∑ j, kernel t i j * kernel t j k) = kernel t i k := by
  rw [kernel_sum_left]
  have hz : (∑ j, kernel t j k) = 0 := by
    simp_rw [kernel_symm t _ k]
    rw [kernel_sum, ht]
    ring
  rw [hz]
  ring

private theorem trace_three (t : ℝ) (ht : (Fintype.card ι : ℝ) * t = 1) :
    (∑ i : ι, ∑ j, ∑ k, kernel t i j * kernel t j k * kernel t k i) =
      (Fintype.card ι : ℝ) - 1 := by
  calc
    (∑ i : ι, ∑ j, ∑ k, kernel t i j * kernel t j k * kernel t k i) =
        ∑ i : ι, ∑ j, kernel t i j * (∑ k, kernel t j k * kernel t k i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ i : ι, ∑ j, kernel t i j * kernel t j i := by simp_rw [kernel_comp t ht]
    _ = ∑ i : ι, kernel t i i := by simp_rw [kernel_comp t ht]
    _ = (Fintype.card ι : ℝ) - 1 := by
      simp only [kernel, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [ht]

private theorem trace_four (t : ℝ) (ht : (Fintype.card ι : ℝ) * t = 1) :
    (∑ i : ι, ∑ j, ∑ k, ∑ l,
      kernel t i j * kernel t j k * kernel t k l * kernel t l i) =
      (Fintype.card ι : ℝ) - 1 := by
  calc
    (∑ i : ι, ∑ j, ∑ k, ∑ l,
        kernel t i j * kernel t j k * kernel t k l * kernel t l i) =
        ∑ i : ι, ∑ j, ∑ k,
          kernel t i j * kernel t j k * (∑ l, kernel t k l * kernel t l i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ i : ι, ∑ j, ∑ k,
        kernel t i j * kernel t j k * kernel t k i := by simp_rw [kernel_comp t ht]
    _ = (Fintype.card ι : ℝ) - 1 := trace_three t ht

/-- Normalization fixes the common mass; no class-count assumption is hidden. -/
theorem uniform_mass [Nonempty ι] (p : ι → ℝ) (hp : ∑ i, p i = 1)
    (hu : Uniform p) (i : ι) : (Fintype.card ι : ℝ) * p i = 1 := by
  have h : (∑ j, p j) = (Fintype.card ι : ℝ) * p i := by
    simp_rw [hu _ i]
    simp
  linarith

/-- Every uniform model has zero observable degree variance. -/
theorem variance_zero_uniform [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hu : Uniform p) : degreeVariance p b δ = 0 := by
  let i : ι := Classical.choice inferInstance
  have hd : ∀ j, degree p b δ j = b + δ * p i := by
    intro j
    rw [degree_eq p b δ hp j, hu j i]
  have hs : ∀ k, star p b δ k = (b + δ * p i) ^ k := by
    intro k
    simp only [star, hd, ← Finset.sum_mul, hp, one_mul]
  simp [degreeVariance, hs]

/-- The variance distinguishes the uniform and nonuniform branches exactly. -/
theorem variance_zero_iff_uniform [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) :
    degreeVariance p b δ = 0 ↔ Uniform p := by
  constructor
  · intro hz
    by_contra hnon
    have := variance_pos_of_nonuniform p b δ hp hpos hδ hnon
    linarith
  · exact variance_zero_uniform p b δ hp

/-- Explicit third and fourth mean-centered cycles for arbitrary uniform class count.
This recovers, in a compact form, the uniform identification already in AMR (2011). -/
theorem uniform_cycles (p : ι → ℝ) (b δ t : ℝ)
    (hp : ∑ i, p i = 1) (hu : ∀ i, p i = t)
    (ht : (Fintype.card ι : ℝ) * t = 1) :
    star p b δ 1 = b + δ * t ∧
    centeredTriangle p b δ (star p b δ 1) =
      ((Fintype.card ι : ℝ) - 1) * (δ * t) ^ 3 ∧
    centeredCycle4 p b δ (star p b δ 1) =
      ((Fintype.card ι : ℝ) - 1) * (δ * t) ^ 4 := by
  have hd : ∀ i, degree p b δ i = b + δ * t := by
    intro i
    rw [degree_eq p b δ hp i, hu i]
  have hm : star p b δ 1 = b + δ * t := by
    simp only [star, hd, pow_one, ← Finset.sum_mul, hp, one_mul]
  have hc : ∀ i j : ι, conn b δ i j - (b + δ * t) = δ * kernel t i j := by
    intro i j
    by_cases hij : i = j <;> simp [conn, kernel, hij] <;> ring
  have h3 : centeredTriangle p b δ (star p b δ 1) =
      (δ * t) ^ 3 * (∑ i : ι, ∑ j, ∑ k,
        kernel t i j * kernel t j k * kernel t k i) := by
    simp only [centeredTriangle, hm, hc, hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h4 : centeredCycle4 p b δ (star p b δ 1) =
      (δ * t) ^ 4 * (∑ i : ι, ∑ j, ∑ k, ∑ l,
        kernel t i j * kernel t j k * kernel t k l * kernel t l i) := by
    simp only [centeredCycle4, hm, hc, hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [trace_three t ht] at h3
  rw [trace_four t ht] at h4
  exact ⟨hm, by linarith [h3], by linarith [h4]⟩

/-- Uniform positive models, including unknown Q, have an explicit rational inverse. -/
theorem uniform_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) (hu : Uniform p) :
    star p b δ 1 - uniformU p b δ = b ∧
    uniformQ p b δ = (Fintype.card ι : ℝ) := by
  let i : ι := Classical.choice inferInstance
  let t := p i
  have ht : (Fintype.card ι : ℝ) * t = 1 := uniform_mass p hp hu i
  have hct : 1 < (Fintype.card ι : ℝ) := by
    have hn : 1 < Fintype.card ι := by omega
    exact_mod_cast hn
  have hn : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ne_of_gt (hpos i)
  have hu' : ∀ j, p j = t := fun j => hu j i
  obtain ⟨hm, h3, h4⟩ := uniform_cycles p b δ t hp hu' ht
  have hv : uniformU p b δ = δ * t := by
    unfold uniformU
    rw [h3, h4]
    field_simp [hn, hδ, ht0]
    <;> ring
  refine ⟨?_, ?_⟩
  · rw [hm, hv]
    ring
  · unfold uniformQ
    rw [h3, h4]
    field_simp [hn, hδ, ht0]
    <;> ring

end AffiliationMoments
