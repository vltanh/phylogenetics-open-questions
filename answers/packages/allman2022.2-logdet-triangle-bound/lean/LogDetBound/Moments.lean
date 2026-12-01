import LogDetBound.Defs

namespace LogDetBound

open Matrix
open scoped BigOperators

noncomputable section

variable {ι Ω κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ]

lemma expect_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expect w f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hf ω)

lemma expect_sum (w : Ω → ℝ) (f : κ → Ω → ℝ) :
    expect w (fun ω => ∑ i, f i ω) = ∑ i, expect w (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_square_sum (w : Ω → ℝ) (f : κ → Ω → ℝ) :
    expect w (fun ω => (∑ i, f i ω) ^ 2) =
      ∑ i, ∑ j, expect w (fun ω => f i ω * f j ω) := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [expect_sum]
  congr 1
  funext i
  simpa only [mul_comm] using expect_sum w (fun j ω => f i ω * f j ω)

lemma expect_square_add (w : Ω → ℝ) (f g : Ω → ℝ) (a : ℝ) :
    expect w (fun ω => (f ω + a * g ω) ^ 2) =
      expect w (fun ω => f ω ^ 2) +
      2 * a * expect w (fun ω => f ω * g ω) +
      a ^ 2 * expect w (fun ω => g ω ^ 2) := by
  unfold expect
  calc
    _ = ∑ ω, (w ω * f ω ^ 2 + 2 * a * (w ω * (f ω * g ω)) +
        a ^ 2 * (w ω * g ω ^ 2)) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sum_same_or_other {n : ℕ} (i : Fin n) (d a : ℝ) :
    (∑ j : Fin n, if i = j then d else a) = d + ((n : ℝ) - 1) * a := by
  calc
    _ = ∑ j : Fin n, (a + if i = j then d - a else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib]; ring

/-- Exact second-moment identity, before taking arbitrarily many replicates. -/
theorem score_second_moment {A B D : Mat ι} {n : ℕ}
    (L : ReplicateLaw A B D n) (x y : ι → ℝ) :
    expect L.weight (fun ω => replicateScore n x y ω ^ 2) =
      (n : ℝ) ^ 2 * blockForm A B D x y +
      (n : ℝ) * (bilinear D x x - bilinear A x x) := by
  have hxx : expect L.weight (fun ω => (∑ i : Fin n, x (ω.1 i)) ^ 2) =
      (n : ℝ) * (bilinear D x x + ((n : ℝ) - 1) * bilinear A x x) := by
    rw [expect_square_sum]
    simp_rw [L.within, sum_same_or_other]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hxy : expect L.weight (fun ω => (∑ i : Fin n, x (ω.1 i)) * y ω.2) =
      (n : ℝ) * bilinear B x y := by
    simp_rw [Finset.sum_mul]
    rw [expect_sum]
    simp only [L.cross, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hyy : expect L.weight (fun ω => y ω.2 ^ 2) = bilinear D y y := by
    simpa only [pow_two] using L.outside y y
  unfold replicateScore
  rw [expect_square_add, hxx, hxy, hyy]
  unfold blockForm
  ring

/-- An elementary Archimedean argument replaces an infinite probability-space
construction: a negative leading quadratic coefficient cannot remain nonnegative. -/
lemma nonneg_of_nat_quadratics (q r : ℝ)
    (h : ∀ n : ℕ, 0 < n → 0 ≤ (n : ℝ) ^ 2 * q + (n : ℝ) * r) : 0 ≤ q := by
  by_contra hq
  have hqneg : q < 0 := lt_of_not_ge hq
  have hnq : 0 < -q := neg_pos.mpr hqneg
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (r / (-q)))
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hratio : r / (-q) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hr : r < (n : ℝ) * (-q) := (div_lt_iff₀ hnq).mp hratio
  have hlin : (n : ℝ) * q + r < 0 := by linarith
  have hprod := mul_neg_of_pos_of_neg hnpos hlin
  nlinarith [h n hnNat]

/-- The limiting block quadratic form is positive semidefinite, derived from
finite probability laws rather than postulated as a matrix hypothesis. -/
theorem replicated_block_nonnegative {A B D : Mat ι} (h : Replicable A B D)
    (x y : ι → ℝ) : 0 ≤ blockForm A B D x y := by
  apply nonneg_of_nat_quadratics _ (bilinear D x x - bilinear A x x)
  intro n hn
  obtain ⟨L⟩ := h n hn
  rw [← score_second_moment L x y]
  exact expect_nonneg L.weight L.nonnegative _ fun ω => sq_nonneg _

end
end LogDetBound
