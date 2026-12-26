import NelpPairs.Defs

namespace NelpPairs.Arith

open Finset Matrix

variable {ι : Type} [Fintype ι]

/-- Coefficients of differences of subset sums. -/
def Digit (t : ℝ) : Prop := t = -1 ∨ t = 0 ∨ t = 1

private lemma Digit.int {t : ℝ} (h : Digit t) : ∃ z : ℤ, (z : ℝ) = t := by
  rcases h with rfl | rfl | rfl
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma Digit.mul_le_one {t : ℝ} (h : Digit t) : t * t ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

private lemma prod_bound (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (h : ∑ i, s i ≤ (Fintype.card ι : ℝ) * Fintype.card ι) :
    ∏ i, s i ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have hd : 0 < (Fintype.card ι : ℝ) := by positivity
    have hg := Real.geom_mean_le_arith_mean univ (fun _ => 1) s
      (fun _ _ => by norm_num) (by simpa using hd) (fun i _ => hs i)
    simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at hg
    have h0 := prod_nonneg (s := univ) (fun i _ => hs i)
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg h0 _)
      (hg.trans ((div_le_iff₀ hd).mpr h)) (Fintype.card ι)
    rwa [Real.rpow_inv_natCast_pow h0 Fintype.card_pos.ne'] at hp

variable [DecidableEq ι]

/-- Hadamard's bound for matrices with entries in `{-1, 0, 1}`, via the
arithmetic and geometric means of the eigenvalues of the Gram matrix. -/
private lemma det_bound (A : Matrix ι ι ℝ) (hA : ∀ i j, Digit (A i j)) :
    |A.det| ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  have hpos := posSemidef_conjTranspose_mul_self A
  have htrace : (Aᴴ * A).trace ≤ (Fintype.card ι : ℝ) * Fintype.card ι := by
    calc
      _ ≤ ∑ _ : ι, ∑ _ : ι, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial]
        exact sum_le_sum fun j _ => (hA j i).mul_le_one
      _ = _ := by simp
  rw [hpos.isHermitian.trace_eq_sum_eigenvalues] at htrace
  rw [show |A.det| ^ 2 = (Aᴴ * A).det by simp [Matrix.det_mul, sq],
    hpos.isHermitian.det_eq_prod_eigenvalues]
  exact prod_bound _ hpos.eigenvalues_nonneg htrace

private lemma abs_det_nat (A : Matrix ι ι ℝ) (hA : ∀ i j, Digit (A i j)) :
    ∃ a : ℕ, |A.det| = (a : ℝ) := by
  choose z hz using fun i j => (hA i j).int
  let B : Matrix ι ι ℤ := Matrix.of z
  have h : (Int.castRingHom ℝ).mapMatrix B = A := by
    ext i j
    exact hz i j
  refine ⟨B.det.natAbs, ?_⟩
  rw [← h, ← RingHom.map_det]
  simp

/-- Clearing the denominator in Cramer's rule for a positive solution. -/
lemma cramer_bound (A : Matrix ι ι ℝ) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (hunit : IsUnit A) (hA : ∀ i j, Digit (A i j)) (hb : ∀ i, Digit ((A *ᵥ x) i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ∃ a : ℕ, 0 < a ∧ c * x i = (a : ℝ) ∧
      a ^ 2 ≤ Fintype.card ι ^ Fintype.card ι := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hpos := abs_pos.mpr hdet.ne_zero
  refine ⟨|A.det|, hpos, fun i => ?_⟩
  let B := A.updateCol i (A *ᵥ x)
  have hB : ∀ r j, Digit (B r j) := by
    intro r j
    dsimp [B]
    rw [updateCol_apply]
    split
    · exact hb r
    · exact hA r j
  have hBi : |B.det| = |A.det| * x i := by
    have hc := A.det_smul_inv_mulVec_eq_cramer (A *ᵥ x) hdet
    rw [mulVec_mulVec, A.nonsing_inv_mul hdet, one_mulVec] at hc
    dsimp [B]
    rw [← cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hx i)]
  obtain ⟨a, ha⟩ := abs_det_nat B hB
  refine ⟨a, ?_, hBi.symm.trans ha, ?_⟩
  · have := mul_pos hpos (hx i)
    rw [← hBi, ha] at this
    exact_mod_cast this
  · have := det_bound B hB
    rw [ha] at this
    exact_mod_cast this

end NelpPairs.Arith
