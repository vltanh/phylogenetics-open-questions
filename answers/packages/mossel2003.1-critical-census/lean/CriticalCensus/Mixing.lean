module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

private theorem stationary_pow {q : ℕ} {M : Channel q} {π : Vec q} (hs : Stationary M π)
    (n : ℕ) (a : Fin q) : ∑ i, π i * (M ^ n) i a = π a := by
  have h : Matrix.vecMul π M = π := funext hs.2.2
  suffices Matrix.vecMul π (M ^ n) = π from congrFun this a
  induction n with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]

/-- Removing the common stationary mass leaves a nonnegative kernel of row sum `1 - δ`. -/
private theorem mixing_step {q : ℕ} {M : Channel q} {π : Vec q} {L n : ℕ} {δ R : ℝ}
    (hs : Stationary M π) (hL : ∀ i, ∑ j, (M ^ L) i j = 1)
    (hminor : ∀ i j, δ * π j ≤ (M ^ L) i j) (a : Fin q)
    (hbound : ∀ j, |(M ^ n) j a - π a| ≤ R) (i : Fin q) :
    |(M ^ (n+L)) i a - π a| ≤ (1 - δ) * R := by
  have hsum : ∑ j, ((M ^ L) i j - δ * π j) = 1 - δ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hL, hs.2.1, mul_one]
  have hdiff : (M ^ (n+L)) i a - π a =
      ∑ j, ((M ^ L) i j - δ * π j) * ((M ^ n) j a - π a) := by
    rw [Nat.add_comm n L, pow_add, Matrix.mul_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, stationary_pow hs]
    ring
  rw [hdiff, ← hsum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hw := sub_nonneg.mpr (hminor i j)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hbound j) hw

theorem mixing {q : ℕ} {M : Channel q} {π : Vec q}
    (hM : Stochastic M) (hp : Primitive M) (hs : Stationary M π) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ α < 1 ∧
      ∀ (n : ℕ) i a, |(M ^ n) i a - π a| ≤ A * α ^ n := by
  obtain ⟨L, hL, hpos⟩ := hp
  have hpowers (n : ℕ) : M ^ n ∈ Matrix.rowStochastic ℝ (Fin q) :=
    pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hM) n
  have hπ (i : Fin q) : π i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => (hs.1 j).le) (Finset.mem_univ i)).trans_eq hs.2.1
  obtain ⟨i₀, _⟩ := Finset.nonempty_of_sum_ne_zero (hs.2.1.trans_ne one_ne_zero)
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ
    (fun x : Fin q × Fin q => (M ^ L) x.1 x.2) ⟨(i₀, i₀), Finset.mem_univ _⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min zero_lt_one (hpos x.1 x.2))
  obtain ⟨hδ₁, hδm⟩ := lt_min_iff.mp hδ'
  have hminor (i j : Fin q) : δ * π j ≤ (M ^ L) i j :=
    (mul_le_of_le_one_right hδ.le (hπ j)).trans
      (hδm.le.trans (hx (i, j) (Finset.mem_univ _)))
  have hρ := sub_pos.mpr hδ₁
  let α := (1 - δ) ^ (L : ℝ)⁻¹
  have ha : 0 < α := Real.rpow_pos_of_pos hρ _
  have ha' : α < 1 := Real.rpow_lt_one hρ.le (sub_lt_self _ hδ) (by positivity)
  have hroot : α ^ L = 1 - δ := Real.rpow_inv_natCast_pow hρ.le hL.ne'
  refine ⟨(α ^ L)⁻¹, α, by positivity, ha, ha', ?_⟩
  have hres (r : ℕ) (hr : r < L) (k : ℕ) (a : Fin q) :
      ∀ i, |(M ^ (r + L * k)) i a - π a| ≤ (α ^ L)⁻¹ * α ^ (r + L * k) := by
    induction k with
    | zero =>
      intro i
      rw [Nat.mul_zero, Nat.add_zero]
      refine le_trans (b := 1) (abs_sub_le_iff.mpr ⟨?_, ?_⟩) ?_
      · exact (sub_le_self _ (hs.1 a).le).trans (Matrix.le_one_of_mem_rowStochastic (hpowers r))
      · exact (sub_le_self _ (Matrix.nonneg_of_mem_rowStochastic (hpowers r))).trans (hπ a)
      · exact (one_le_inv_mul₀ (pow_pos ha L)).mpr (pow_le_pow_of_le_one ha.le ha'.le hr.le)
    | succ k ih =>
      intro i
      rw [Nat.mul_succ, ← Nat.add_assoc]
      refine (mixing_step hs (Matrix.sum_row_of_mem_rowStochastic (hpowers L))
        hminor a ih i).trans_eq ?_
      rw [pow_add, ← hroot]
      ring
  intro n i a
  simpa only [Nat.mod_add_div] using hres (n % L) (Nat.mod_lt n hL) (n / L) a i

end CriticalCensus
