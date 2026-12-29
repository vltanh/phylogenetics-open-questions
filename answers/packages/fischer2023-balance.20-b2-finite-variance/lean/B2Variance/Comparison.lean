module

public import B2Variance.PDABridge

@[expose] public section

namespace B2Variance

theorem central_lower (k : ℕ) :
    (63 / 256 : ℚ) * 11 / (k + 11 : ℚ) ≤ centralFactor (k + 5) := by
  induction k with
  | zero => norm_num [centralFactor, Nat.centralBinom, Nat.choose]
  | succ k ih =>
    rw [show k + 1 + 5 = k + 5 + 1 by omega,centralFactor_step]
    push_cast
    have h : 0 ≤ 1 - 1 / (2 * ((k : ℚ) + 5 + 1)) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℚ) k]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h)
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity

theorem harmonic2_lower (k : ℕ) :
    (5269 / 3600 : ℚ) + (1 / 6 - 1 / (k + 6 : ℚ)) ≤ harmonic2 (k + 5) := by
  induction k with
  | zero => norm_num [harmonic2, Finset.sum_range_succ]
  | succ k ih =>
    rw [show k + 1 + 5 = k + 5 + 1 by omega,harmonic2,Finset.sum_range_succ]
    change _ ≤ harmonic2 (k + 5) + _
    push_cast
    refine le_trans ?_ (add_le_add_left ih _)
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity

theorem yule_envelope (k : ℕ) :
    variance (yule (k + 5)) ≤
      2 - 2 * ((63 / 256 : ℚ) * 11 / (k + 11 : ℚ)) -
       (5269 / 3600 + (1 / 6 - 1 / (k + 6 : ℚ))) := by
  rw [yule_variance]
  linarith [central_lower k,harmonic2_lower k]

def drive (n : ℕ) : ℚ :=
  ((n : ℚ) - 1) * (n : ℚ) ^ 2 * (n + 1) /
    (2 * (n + 2 : ℚ) * (n + 3) ^ 2 * (n + 4))

def factor (n : ℕ) : ℚ := (n + 2 : ℚ) / (4 * (2 * n + 1))

theorem pda_sandwich (k : ℕ) :
    0 ≤ variance (pda (k + 2)) ∧ variance (pda (k + 2)) ≤ drive (k + 1) := by
  induction k with
  | zero =>
    rw [pda_variance_step 1, pda_variance_step 0]
    norm_num [drive, variance, pda, entropy]
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pda_variance_step]
    change 0 ≤ drive (k + 2) - factor (k + 2) * variance (pda (k + 2)) ∧
      drive (k + 2) - factor (k + 2) * variance (pda (k + 2)) ≤ drive (k + 2)
    have hb : 0 ≤ factor (k + 2) := by unfold factor; positivity
    constructor
    · apply sub_nonneg.mpr
      refine le_trans (mul_le_mul_of_nonneg_left ih.2 hb) ?_
      unfold drive factor
      push_cast
      rw [← sub_nonneg]
      field_simp
      ring_nf
      positivity
    · exact sub_le_self _ (mul_nonneg hb ih.1)

theorem pda_exceeds_yule (k : ℕ) :
    variance (yule (k + 5)) < variance (pda (k + 5)) := by
  apply lt_of_le_of_lt (yule_envelope k)
  rw [show k + 5 = k + 4 + 1 by omega,pda_variance_step]
  have hb : 0 ≤ factor (k + 4) := by unfold factor; positivity
  apply lt_of_lt_of_le _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (pda_sandwich (k + 2)).2 hb) (drive (k + 4)))
  unfold drive factor
  push_cast
  rw [← sub_pos]
  field_simp
  ring_nf
  positivity

theorem variance_crossing (n : ℕ) :
    (n ≤ 2 → variance (yule n) = variance (pda n)) ∧
    (3 ≤ n → n ≤ 4 → variance (pda n) < variance (yule n)) ∧
    (5 ≤ n → variance (yule n) < variance (pda n)) := by
  by_cases h : 5 ≤ n
  · exact ⟨by omega,by omega,fun _ => by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_comm]
      exact pda_exceeds_yule k⟩
  have : n ≤ 4 := by omega
  interval_cases n <;>
    simp only [pda_variance_step 3, pda_variance_step 2, pda_variance_step 1,
      pda_variance_step 0, yule_variance] <;>
    norm_num [harmonic2, Finset.sum_range_succ, centralFactor, Nat.centralBinom,
      Nat.choose,variance,pda,entropy]

theorem yule_strict (k : ℕ) :
    variance (yule (k + 2)) < variance (yule (k + 3)) := by
  have bound (j : ℕ) : 1 / (j + 3 : ℚ) < centralFactor (j + 2) := by
    induction j with
    | zero => norm_num [centralFactor,Nat.centralBinom,Nat.choose]
    | succ j ih =>
      rw [show j + 1 + 2 = j + 2 + 1 by omega,centralFactor_step]
      push_cast
      have hp : 0 < 1 - 1 / (2 * ((j : ℚ) + 2 + 1)) := by
        field_simp
        linarith [Nat.cast_nonneg (α := ℚ) j]
      apply lt_trans _ (mul_lt_mul_of_pos_left ih hp)
      rw [← sub_pos]
      field_simp
      ring_nf
      positivity
  rw [show k + 3 = k + 2 + 1 by omega, yule_variance_step (k + 2), yule_collision]
  push_cast
  rw [show (k : ℚ) + 2 + 1 = k + 3 by ring]
  have h := div_lt_div_of_pos_right (bound k) (show 0 < (k : ℚ) + 3 by positivity)
  rw [div_div,← pow_two] at h
  linarith

theorem pda_increments (k : ℕ) :
    let d := variance (pda (k + 3)) - variance (pda (k + 2))
    0 < d ∧ d ≤ drive (k + 2) - drive (k + 1) +
      (factor (k + 1) - factor (k + 2)) / 2 := by
  induction k with
  | zero =>
    dsimp only
    rw [pda_variance_step 2,pda_variance_step 1,pda_variance_step 0]
    norm_num [factor,drive,variance,pda,entropy]
  | succ k ih =>
    have aux (n : ℕ) :
        variance (pda (n + 1)) = drive n - factor n * variance (pda n) :=
      pda_variance_step n
    have prev := pda_sandwich k
    have vmax : variance (pda (k + 2)) ≤ 1 / 2 := by
      refine le_trans prev.2 ?_
      unfold drive
      push_cast
      rw [← sub_nonneg]
      field_simp
      ring_nf
      positivity
    have dec : 0 ≤ factor (k + 2) - factor (k + 3) := by
      unfold factor
      push_cast
      field_simp
      ring_nf
      positivity
    have hp : 0 < factor (k + 3) := by unfold factor; positivity
    have calc_step :
        variance (pda (k + 4)) - variance (pda (k + 3)) =
        drive (k + 3) - drive (k + 2) -
          factor (k + 3) * (variance (pda (k + 3)) - variance (pda (k + 2))) +
          (factor (k + 2) - factor (k + 3)) * variance (pda (k + 2)) := by
      rw [aux (k+3), aux (k+2)]
      ring
    dsimp only
    rw [calc_step]
    constructor
    · have h : factor (k + 3) * (drive (k + 2) - drive (k + 1) +
          (factor (k + 1) - factor (k + 2)) / 2) < drive (k + 3) - drive (k + 2) := by
        unfold drive factor
        push_cast
        rw [← sub_pos]
        field_simp
        ring_nf
        positivity
      exact add_pos_of_pos_of_nonneg
        (sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ih.2 hp.le) h))
        (mul_nonneg dec prev.1)
    · exact add_le_add (sub_le_self _ (mul_pos hp ih.1).le)
        (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left vmax dec)

theorem pda_strict (k : ℕ) :
    variance (pda (k + 2)) < variance (pda (k + 3)) :=
  sub_pos.mp (pda_increments k).1

end B2Variance
