module

public import CriticalCensus.Stride

@[expose] public noncomputable section

namespace CriticalCensus

private theorem expansion_power_norm {q : ℕ} {T : Channel q}
    (ht : ∀ i j, 0 ≤ T i j) {u : Vec q} (hu : ∀ i, 0 ≤ u i)
    {t : ℝ} (ht₀ : 0 < t) (he : ∀ i, t * u i ≤ T.mulVec u i) (m s : ℕ) :
    t ^ s * ‖(T ^ m).mulVec u‖ ≤ ‖(T ^ (m + s)).mulVec u‖ := by
  have hmono (n : ℕ) : Monotone (T ^ n).mulVec := by
    intro x y hxy
    induction n with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using hxy
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (ht i j)
  have hstep (n : ℕ) : t • (T ^ n).mulVec u ≤ (T ^ (n + 1)).mulVec u := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact hmono n he
  have hgrowth : t ^ s • (T ^ m).mulVec u ≤ (T ^ (m + s)).mulVec u := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', mul_smul, ← Nat.add_assoc]
      exact (smul_le_smul_of_nonneg_left ih ht₀.le).trans (hstep _)
  have hnonneg : 0 ≤ (T ^ m).mulVec u := by
    simpa only [Matrix.mulVec_zero] using hmono m (show 0 ≤ u from hu)
  have ht' := pow_nonneg ht₀.le s
  have hnorm : ‖t ^ s • (T ^ m).mulVec u‖ ≤ ‖(T ^ (m + s)).mulVec u‖ := by
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (smul_nonneg ht' hnonneg)]
    exact hgrowth.trans (le_abs_self _)
  rwa [norm_smul, Real.norm_of_nonneg ht'] at hnorm

theorem expansion_excludes_disk {q : ℕ} {T : Channel q}
    (ht : ∀ i j, 0 ≤ T i j) {u : Vec q} (hu : ∀ i, 0 ≤ u i)
    (hn : ∃ i, 0 < u i) {t : ℝ} (hp : 1 < t)
    (he : ∀ i, t * u i ≤ T.mulVec u i) :
    ¬ spectralBound T := by
  intro hs
  obtain ⟨i, hi⟩ := hn
  obtain ⟨D, hD, hstride⟩ := stride_control i.pos T hs
  have ht₀ : 0 < t := zero_lt_one.trans hp
  have hu' : u ≠ 0 := by
    intro h
    simp [h] at hi
  have hgrow := expansion_power_norm ht hu ht₀ he
  have hbound (s : ℕ) : (t ^ 2) ^ s ≤ D * q := by
    let n := q * s
    have hpos : 0 < ‖(T ^ n).mulVec u‖ := by
      have h := hgrow 0 n
      rw [pow_zero, Matrix.one_mulVec, Nat.zero_add] at h
      exact (mul_pos (pow_pos ht₀ n) (norm_pos_iff.mpr hu')).trans_le h
    have hearlier (p : ℕ) (h : p ∈ Finset.range q) :
        t ^ s * ‖(T ^ (n - (p + 1) * s)).mulVec u‖ ≤ ‖(T ^ n).mulVec u‖ := by
      have hle : (p + 1) * s ≤ n := Nat.mul_le_mul_right s (Finset.mem_range.mp h)
      have hpow := pow_le_pow_right₀ hp.le (Nat.le_mul_of_pos_left s (Nat.succ_pos p))
      have hmul := hgrow (n - (p + 1) * s) ((p + 1) * s)
      rw [Nat.sub_add_cancel hle] at hmul
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hmul
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    rw [pow_right_comm t 2 s]
    calc
      _ ≤ (t ^ s) ^ 2 * (D * ∑ p ∈ Finset.range q,
          ‖(T ^ (n - (p + 1) * s)).mulVec u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hstride s n le_rfl u) (sq_nonneg _)
      _ = D * ∑ p ∈ Finset.range q, (t ^ s * ‖(T ^ (n - (p + 1) * s)).mulVec u‖) ^ 2 := by
        rw [mul_left_comm, Finset.mul_sum]
        simp only [mul_pow]
      _ ≤ D * ∑ _p ∈ Finset.range q, ‖(T ^ n).mulVec u‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p h => ?_) hD.le
        exact pow_le_pow_left₀ (by positivity) (hearlier p h) 2
      _ = _ := by simp [mul_assoc]
  obtain ⟨s, hlarge⟩ := pow_unbounded_of_one_lt (D * q) (one_lt_pow₀ hp two_ne_zero)
  exact hlarge.not_ge (hbound s)

end CriticalCensus
