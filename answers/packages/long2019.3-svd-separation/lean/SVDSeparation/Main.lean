import SVDSeparation.Defs

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace SVDSeparation
open scoped BigOperators

lemma sign_abs (i : State) : |sign i| = 1 := by
  fin_cases i <;> norm_num [sign]

lemma weight_abs (x : Pattern) : |weight x| = 1 := by
  simp [weight, abs_mul, sign_abs]

lemma weight_le (x : Pattern) : weight x ≤ 1 := by
  simpa [weight_abs] using le_abs_self (weight x)

lemma obstruction_mass (a : ℝ) : mass (obstruction a) = 1 := by
  norm_num [mass, obstruction, weight, sign, Fintype.sum_prod_type, Fin.sum_univ_succ]
  <;> ring

lemma obstruction_positive {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    FullSupport (obstruction a) := by
  intro x
  unfold obstruction
  have h := mul_le_mul_of_nonneg_left (weight_le x) ha
  apply div_pos _ (by norm_num)
  nlinarith

theorem obstruction_probability {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Probability (obstruction a) ∧ FullSupport (obstruction a) := by
  have hp := obstruction_positive ha ha1
  exact ⟨⟨fun x => le_of_lt (hp x), obstruction_mass a⟩, hp⟩

theorem obstruction_marginals (a : ℝ) (i : State) :
    marginal0 (obstruction a) i = 1/4 ∧ marginal1 (obstruction a) i = 1/4 ∧
    marginal2 (obstruction a) i = 1/4 ∧ marginal3 (obstruction a) i = 1/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    fin_cases i <;>
      norm_num [marginal0, marginal1, marginal2, marginal3, obstruction, weight,
        sign, Fin.sum_univ_succ] <;> ring

theorem obstruction_contrast (a : ℝ) : contrast (obstruction a) = -a := by
  norm_num [contrast, obstruction, weight, sign, Fintype.sum_prod_type, Fin.sum_univ_succ]
  <;> ring

lemma contrast_difference (p q : Tensor) :
    contrast p - contrast q = ∑ x, weight x * (p x - q x) := by
  simp [contrast, mul_sub, Finset.sum_sub_distrib]

theorem contrast_lipschitz (p q : Tensor) : |contrast p - contrast q| ≤ 2 * tv p q := by
  rw [contrast_difference]
  calc
    |∑ x, weight x * (p x - q x)| ≤ ∑ x, |weight x * (p x - q x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| := by simp [abs_mul, weight_abs]
    _ = 2 * tv p q := by unfold tv; ring

theorem negative_contrast_distance {p q : Tensor} {a : ℝ}
    (hp : contrast p = -a) (hq : nonnegativeContrast q) : a / 2 ≤ tv p q := by
  have h := contrast_lipschitz p q
  have h' : a ≤ |contrast p - contrast q| := by
    rw [hp]
    unfold nonnegativeContrast at hq
    have := neg_le_abs (-a - contrast q)
    linarith
  linarith

lemma uniform_contrast : contrast uniform = 0 := by
  norm_num [contrast, uniform, weight, sign, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem obstruction_tv_uniform {a : ℝ} (ha : 0 ≤ a) : tv (obstruction a) uniform = a / 2 := by
  have h (x : Pattern) : |obstruction a x - uniform x| = a / 256 := by
    have he : obstruction a x - uniform x = -(a * weight x) / 256 := by
      unfold obstruction uniform; ring
    rw [he]
    simp [abs_div, abs_mul, weight_abs, abs_of_nonneg ha]
  simp [tv, h, Fintype.card_prod]
  <;> ring

theorem obstruction_exact_distance {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {d : ℝ | ∃ q : Tensor, nonnegativeContrast q ∧ tv (obstruction a) q = d}
      (a / 2) := by
  constructor
  · exact ⟨uniform, by simp [nonnegativeContrast, uniform_contrast],
      obstruction_tv_uniform ha⟩
  · rintro d ⟨q,hq,rfl⟩
    exact negative_contrast_distance (obstruction_contrast a) hq

lemma affine_rank_two {m n : Type*} [Fintype m] [Fintype n]
    (u v : m → ℝ) (s t : n → ℝ) :
    Matrix.rank ((fun i j => u i * s j + v i * t j) : Matrix m n ℝ) ≤ 2 := by
  let A : Matrix m (Fin 2) ℝ := fun i k => if k = 0 then u i else v i
  let B : Matrix (Fin 2) n ℝ := fun k j => if k = 0 then s j else t j
  have he : ((fun i j => u i * s j + v i * t j) : Matrix m n ℝ) = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp [A, B, Fin.sum_univ_succ]
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

theorem obstruction_ranks (a : ℝ) :
    (flat0 (obstruction a)).rank ≤ 2 ∧ (flat1 (obstruction a)).rank ≤ 2 ∧
    (flat2 (obstruction a)).rank ≤ 2 := by
  have h0 := affine_rank_two (fun ij : Pair => (1-a*sign ij.1*sign ij.2)/256)
    (fun _ : Pair => 0) (fun _ : Pair => 1) (fun _ : Pair => 0)
  have h1 := affine_rank_two (fun _ : Pair => 1/256)
    (fun ij : Pair => -a*sign ij.1/256) (fun _ : Pair => 1) (fun ij : Pair => sign ij.1)
  have h0' : (flat0 (obstruction a)).rank ≤ 2 := by
    have he : flat0 (obstruction a) =
        ((fun ij kl : Pair => ((1-a*sign ij.1*sign ij.2)/256)*1+0*0) : Matrix Pair Pair ℝ) := by
      ext i j
      simp [flat0, obstruction, weight]
      ring
    rw [he]
    exact h0
  have h1' : (flat1 (obstruction a)).rank ≤ 2 := by
    have he : flat1 (obstruction a) =
        ((fun ij kl : Pair => (1/256)*1+(-a*sign ij.1/256)*sign kl.1) : Matrix Pair Pair ℝ) := by
      ext i j
      simp [flat1, obstruction, weight]
      ring
    rw [he]
    exact h1
  have h2' : (flat2 (obstruction a)).rank ≤ 2 := by
    have he : flat2 (obstruction a) =
        ((fun ij kl : Pair => (1/256)*1+(-a*sign ij.1/256)*sign kl.1) : Matrix Pair Pair ℝ) := by
      ext i j
      simp [flat2, obstruction, weight]
      ring
    rw [he]
    exact h1
  exact ⟨h0', h1', h2'⟩

end SVDSeparation
