import CriticalHeight.Probability

noncomputable section

namespace CriticalHeight

variable {Ω : Type*} [Fintype Ω]

theorem mean_div_const (p : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    mean p (fun ω => X ω / c) = mean p X / c := by
  simpa only [div_eq_mul_inv] using mean_mul_const p X c⁻¹

theorem variance_identity (p : Law Ω) (X : Ω → ℝ) :
    variance p X = mean p (fun ω => X ω ^ 2) - (mean p X) ^ 2 := by
  unfold variance moment2
  have hfun : (fun ω => (X ω - mean p X) ^ 2) =
      (fun ω => X ω ^ 2 - (X ω * (2 * mean p X)) + (mean p X) ^ 2) := by
    funext ω
    ring
  rw [hfun, mean_add, mean_sub, mean_mul_const, mean_const]
  ring

theorem variance_le_second (p : Law Ω) (X : Ω → ℝ) :
    variance p X ≤ mean p (fun ω => X ω ^ 2) := by
  rw [variance_identity]
  nlinarith [sq_nonneg (mean p X)]

theorem product_second_le (p : Law Ω) (X Y : Ω → ℝ) (V : ℝ)
    (hX : mean p (fun ω => X ω ^ 4) ≤ V)
    (hY : mean p (fun ω => Y ω ^ 4) ≤ V) :
    mean p (fun ω => (X ω * Y ω) ^ 2) ≤ V := by
  have hp : ∀ ω, (X ω * Y ω) ^ 2 ≤ (X ω ^ 4 + Y ω ^ 4) / 2 := by
    intro ω
    nlinarith [sq_nonneg (X ω ^ 2 - Y ω ^ 2)]
  have h := mean_mono p hp
  rw [mean_div_const, mean_add] at h
  linarith

theorem block_product_variance (p : Law Ω) (X Y : Ω → ℝ) (C L : ℝ)
    (hX : mean p (fun ω => X ω ^ 4) ≤ C * L ^ 2)
    (hY : mean p (fun ω => Y ω ^ 4) ≤ C * L ^ 2) :
    variance p (fun ω => X ω * Y ω) ≤ C * L ^ 2 := by
  exact (variance_le_second p _).trans (product_second_le p X Y _ hX hY)

theorem mean_fin_sum {J : Type*} [Fintype J] (p : Law Ω) (X : J → Ω → ℝ) :
    mean p (fun ω => ∑ j, X j ω) = ∑ j, mean p (X j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem square_sum_expansion {J : Type*} [Fintype J] (x : J → ℝ) :
    (∑ j, x j) ^ 2 = ∑ i, ∑ j, x i * x j := by
  simp [pow_two, Finset.sum_mul_sum]

theorem centered_sum_moment {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0) :
    moment2 p (fun ω => ∑ j, X j ω) (∑ j, m j) =
      ∑ j, moment2 p (X j) (m j) := by
  classical
  unfold moment2
  have hexp : (fun ω => ((∑ j, X j ω) - ∑ j, m j) ^ 2) =
      (fun ω => ∑ i, ∑ j, (X i ω - m i) * (X j ω - m j)) := by
    funext ω
    rw [← Finset.sum_sub_distrib, square_sum_expansion]
  rw [hexp, mean_fin_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_fin_sum]
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hji
    exact hc i j (Ne.symm hji)
  · simp

theorem average_moment_bound {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ) (B L C : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hcard : (Fintype.card J : ℝ) = B)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0)
    (hv : ∀ j, moment2 p (X j) (m j) ≤ C * L ^ 2) :
    moment2 p (fun ω => (∑ j, X j ω) / (B * L))
      ((∑ j, m j) / (B * L)) ≤ C / B := by
  have heq : moment2 p (fun ω => (∑ j, X j ω) / (B * L))
      ((∑ j, m j) / (B * L)) =
      moment2 p (fun ω => ∑ j, X j ω) (∑ j, m j) / (B * L) ^ 2 := by
    unfold moment2
    simp_rw [← sub_div, div_pow]
    exact mean_div_const p _ _
  rw [heq, centered_sum_moment p X m hc]
  have hsum : (∑ j, moment2 p (X j) (m j)) ≤ B * (C * L ^ 2) := by
    calc
      _ ≤ ∑ _j : J, C * L ^ 2 := Finset.sum_le_sum fun j _ => hv j
      _ = B * (C * L ^ 2) := by simp [hcard]
  calc
    _ ≤ B * (C * L ^ 2) / (B * L) ^ 2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = C / B := by field_simp [ne_of_gt hB, ne_of_gt hL] <;> ring

theorem fourth_moment_recurrence (m κ : ℝ) :
    m * κ + 3 * m * (m - 1) + 6 * m + κ =
      (m + 1) * κ + 3 * (m + 1) * m := by ring

theorem average_bias {J : Type*} [Fintype J] (S : J → ℝ)
    (B L p q r : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hcard : (Fintype.card J : ℝ) = B)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hS : ∀ i, |S i - L * p| ≤ r) :
    |(∑ i, q * S i) / (B * L) - p * q| ≤ r / L := by
  have hqr : q * r ≤ r := by nlinarith
  have hlo : ∀ i, L * p * q - r ≤ q * S i := by
    intro i
    rcases abs_le.mp (hS i) with ⟨hl, _⟩
    nlinarith [mul_le_mul_of_nonneg_left hl hq0]
  have hhi : ∀ i, q * S i ≤ L * p * q + r := by
    intro i
    rcases abs_le.mp (hS i) with ⟨_, hh⟩
    nlinarith [mul_le_mul_of_nonneg_left hh hq0]
  have hl : B * (L * p * q - r) ≤ ∑ i, q * S i := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using h
  have hh : (∑ i, q * S i) ≤ B * (L * p * q + r) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hhi i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using h
  have hl' := div_le_div_of_nonneg_right hl (le_of_lt (mul_pos hB hL))
  have hh' := div_le_div_of_nonneg_right hh (le_of_lt (mul_pos hB hL))
  have el : B * (L * p * q - r) / (B * L) = p * q - r / L := by
    field_simp [ne_of_gt hB, ne_of_gt hL] <;> ring
  have eh : B * (L * p * q + r) / (B * L) = p * q + r / L := by
    field_simp [ne_of_gt hB, ne_of_gt hL] <;> ring
  rw [el] at hl'
  rw [eh] at hh'
  apply abs_le.mpr
  constructor <;> linarith

theorem fourth_moment_bound (L κ C : ℝ) (hL : 1 ≤ L)
    (hκ : κ ≤ C) (hC : 3 ≤ C) :
    L * κ + 3 * L * (L - 1) ≤ C * L ^ 2 := by
  have h1 : L * κ ≤ L * C := mul_le_mul_of_nonneg_left hκ (by linarith)
  have h2 : 3 * (L * (L - 1)) ≤ C * (L * (L - 1)) := by
    exact mul_le_mul_of_nonneg_right hC (mul_nonneg (by linarith) (by linarith))
  nlinarith

theorem generator_first (ι z : ℝ) : criticalGenerator ι (fun x => x) z = ι := by
  unfold criticalGenerator
  ring

theorem generator_second (ι z : ℝ) :
    criticalGenerator ι (fun x => x ^ 2) z = 2 * (1 + ι) * z + ι := by
  unfold criticalGenerator
  ring

theorem prefix_variance_nonneg (j A ι : ℝ)
    (hj : 0 ≤ j) (hA : 0 ≤ A) (hι : 0 ≤ ι) :
    0 ≤ prefixVariance j A ι := by unfold prefixVariance; positivity

theorem prefix_variance_bound (j A ι B L D : ℝ)
    (hj : 0 ≤ j) (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hjmax : j ≤ 3 * B * L) (hAD : A ≤ D) (hD : 1 ≤ D)
    (hDBL : D ≤ B * L) :
    prefixVariance j A ι ≤ 8 * B * L * D := by
  have h1 : j * A ≤ (3 * B * L) * D := by
    exact mul_le_mul hjmax hAD hA (by nlinarith)
  have h2 : A ^ 2 + A ≤ D ^ 2 + D := by nlinarith
  have h3 : ι * (A ^ 2 + A) ≤ D ^ 2 + D := by
    calc
      _ ≤ 1 * (A ^ 2 + A) := mul_le_mul_of_nonneg_right hι1 (by positivity)
      _ ≤ D ^ 2 + D := by simpa using h2
  have h4 : D ^ 2 ≤ B * L * D := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hDBL (by linarith : 0 ≤ D)
  have h5 : D ≤ B * L * D := by nlinarith
  unfold prefixVariance
  nlinarith

theorem root_prefix_variance_bound (A ι B L D : ℝ)
    (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hAD : A ≤ D) (hD : 1 ≤ D) (hDBL : D ≤ B * L) :
    prefixVariance (8 * B * L) A ι ≤ 18 * B * L * D := by
  have h1 : (8 * B * L) * A ≤ (8 * B * L) * D :=
    mul_le_mul_of_nonneg_left hAD (by nlinarith)
  have h2 : A ^ 2 + A ≤ D ^ 2 + D := by nlinarith
  have h3 : ι * (A ^ 2 + A) ≤ D ^ 2 + D := by
    calc
      _ ≤ 1 * (A ^ 2 + A) := mul_le_mul_of_nonneg_right hι1 (by positivity)
      _ ≤ D ^ 2 + D := by simpa using h2
  have h4 : D ^ 2 ≤ B * L * D := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hDBL (by linarith : 0 ≤ D)
  have h5 : D ≤ B * L * D := by nlinarith
  unfold prefixVariance
  nlinarith

end CriticalHeight
