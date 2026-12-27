import AlternativePenalties.Defs

open scoped BigOperators

namespace AlternativePenalties

/-- Squared Euclidean length of a coordinate vector is nonnegative. -/
theorem normSq_nonneg {n : ℕ} (v : Vec n) : 0 ≤ normSq v := by
  unfold normSq inner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem normSq_zero_iff {n : ℕ} (v : Vec n) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have bound := Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    change v i * v i ≤ normSq v at bound
    rw [h] at bound
    have : v i = 0 := by nlinarith
    exact this
  · rintro rfl
    simp [normSq, inner]

theorem normSq_sub {n : ℕ} (v w : Vec n) : normSq (v - w) = normSq v - 2 * inner v w + normSq w := by
  unfold normSq inner
  simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

private theorem residual_expansion {n : ℕ} (row v : Vec n) (s : ℝ) :
    normSq (fun e => row e - s * v e) = normSq row - (2 * s) * inner row v + s^2 * normSq v := by
  unfold normSq inner
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem profile_eq_affine {n b : ℕ} (a : Vec n) (B : Fin n → Vec b)
    (positive : 0 < profileDenom a B) (v : Vec b) :
    olsenScore a B v =
      (∑ i, a i * normSq (B i)) - 2 * profileDenom a B * inner (olsenCenter a B) v +
        profileDenom a B * normSq v := by
  have coefficient (j : Fin b) : profileDenom a B * olsenCenter a B j =
      ∑ i, a i * totals B i * B i j := by
    unfold olsenCenter
    field_simp
  have cross : (∑ i, a i * 2 * totals B i * inner (B i) v) =
      2 * profileDenom a B * inner (olsenCenter a B) v := by
    unfold inner
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have h : (∑ i, a i * 2 * totals B i * (B i j * v j)) =
        (∑ i, a i * totals B i * B i j) * (2 * v j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h, ← coefficient j]
    ring
  unfold olsenScore
  simp_rw [residual_expansion, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [cross, ← Finset.sum_mul, ← profileDenom]

/-- The Olsen center belongs to the simplex and the residual completes a square around it. -/
theorem olsen_profile {n b : ℕ} (a : Vec n) (B : Fin n → Vec b)
    (ha : posSimplex a) (hB : ∀ i e, 0 ≤ B i e)
    (hW : 0 < profileDenom a B) (v : Vec b) :
    simplex (olsenCenter a B) ∧
      olsenScore a B v = olsenPenalty a B +
        profileDenom a B * normSq (v - olsenCenter a B) := by
  have hs (i : Fin n) : 0 ≤ totals B i := Finset.sum_nonneg fun e _ => hB i e
  have total : (∑ e, olsenCenter a B e) = 1 := by
    unfold olsenCenter
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change (∑ i, a i * (totals B i * totals B i)) / profileDenom a B = 1
    rw [div_eq_iff hW.ne', one_mul, profileDenom]
    simp_rw [pow_two]
  refine ⟨⟨fun e => div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (ha.1 i).le (hs i)) (hB i e)) hW.le, total⟩, ?_⟩
  unfold olsenPenalty
  rw [profile_eq_affine a B hW v, profile_eq_affine a B hW (olsenCenter a B), normSq_sub]
  have symmetry : inner v (olsenCenter a B) = inner (olsenCenter a B) v := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [symmetry, show inner (olsenCenter a B) (olsenCenter a B) = normSq (olsenCenter a B) from rfl]
  ring

private theorem profile_zero_rows {n b : ℕ} (a : Vec n) (B : Fin n → Vec b)
    (ha : posSimplex a) (hB : ∀ i e, 0 ≤ B i e) (h : profileDenom a B = 0) :
    ∀ i e, B i e = 0 := by
  intro i e
  have total : totals B i = 0 := by
    have term := Finset.single_le_sum (fun j _ => mul_nonneg (ha.1 j).le (sq_nonneg (totals B j)))
      (Finset.mem_univ i)
    change a i * totals B i ^ 2 ≤ profileDenom a B at term
    rw [h] at term
    by_contra nz
    exact (not_le_of_gt (mul_pos (ha.1 i) (sq_pos_of_ne_zero nz))) term
  have entry := Finset.single_le_sum (fun j _ => hB i j) (Finset.mem_univ e)
  change B i e ≤ totals B i at entry
  linarith [hB i e]

/-- A zero penalty is equivalent to exact proportional branch profiles. -/
theorem olsen_zero_iff_proportional {n b : ℕ} [NeZero b] (a : Vec n) (B : Fin n → Vec b)
    (ha : posSimplex a) (hB : ∀ i e, 0 ≤ B i e) :
    olsenPenalty a B = 0 ↔
      ∃ v : Vec b, simplex v ∧ ∀ i e, B i e = totals B i * v e := by
  classical
  have Wnonneg : 0 ≤ profileDenom a B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha.1 i).le (sq_nonneg (totals B i))
  rcases Wnonneg.eq_or_lt with zero | positive
  · have all := profile_zero_rows a B ha hB zero.symm
    have total (i : Fin n) : totals B i = 0 := by simp [totals, all]
    constructor
    · intro _
      let v : Vec b := fun e => if e = 0 then 1 else 0
      exact ⟨v, ⟨fun i => by dsimp [v]; split_ifs <;> norm_num, by simp [v]⟩,
        fun i e => by simp [all, total]⟩
    · intro _
      simp [olsenPenalty, olsenScore, normSq, inner, all, total]
  · constructor
    · intro hz
      have valid := (olsen_profile a B ha hB positive (olsenCenter a B)).1
      refine ⟨olsenCenter a B, valid, fun i e => ?_⟩
      have entry := Finset.single_le_sum (fun j _ => mul_nonneg (ha.1 j).le
        (normSq_nonneg fun k => B j k - totals B j * olsenCenter a B k)) (Finset.mem_univ i)
      change a i * normSq (fun k => B i k - totals B i * olsenCenter a B k) ≤ olsenPenalty a B at entry
      rw [hz] at entry
      have hnorm := nonpos_of_mul_nonpos_right entry (ha.1 i)
      have exactRow := (normSq_zero_iff _).mp (le_antisymm hnorm (normSq_nonneg _))
      have atE := congrArg (fun v => v e) exactRow
      exact sub_eq_zero.mp atE
    · rintro ⟨v, _, eq⟩
      have obj : olsenScore a B v = 0 := by
        unfold olsenScore
        simp_rw [eq, sub_self, show normSq (fun _ : Fin b => 0) = 0 by simp [normSq, inner], mul_zero,
          Finset.sum_const_zero]
      have weights : 0 ≤ olsenPenalty a B := by
        unfold olsenPenalty olsenScore
        exact Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i).le (normSq_nonneg _)
      rw [(olsen_profile a B ha hB positive v).2] at obj
      linarith [mul_nonneg positive.le (normSq_nonneg (v - olsenCenter a B))]

end AlternativePenalties
