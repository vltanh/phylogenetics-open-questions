import CherryTV.Defs

namespace CherryTV

lemma mass_succ (N : ℕ) (p : Mass) : mass (N + 1) p = mass N p + p (N + 1) := by
  simp [mass, Finset.sum_range_succ]

lemma mass_shift (N : ℕ) (p : Mass) : mass (N + 1) (shift p) = mass N p := by
  simp only [mass, Finset.sum_range_succ', shift, zero_add, add_zero]

lemma support_zero {n : ℕ} {p : Mass} (hp : Supported n p) {k : ℕ}
    (hk : n < k) : p k = 0 := hp k (by omega)

lemma mass_extend {n N : ℕ} {p : Mass} (hp : Supported n p) (hN : n ≤ N) :
    mass N p = mass n p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, mass_succ, ih (by omega),
      support_zero hp (by omega), add_zero]

lemma mean_extend {n N : ℕ} {p : Mass} (hp : Supported n p) (hN : n ≤ N) :
    mean N p = mean n p := by
  have hs : Supported n (fun k => ((k : ℝ) + 1) * p k) := by
    intro k hk
    simp [hp k hk]
  exact mass_extend hs hN

lemma advance_support {n : ℕ} {d : ℝ} {p : Mass} (hp : Supported n p) :
    Supported (n + 1) (advance n d p) := by
  intro k hk
  cases k with
  | zero => simp [advance, stay, birth, shift, hp 0 (by omega)]
  | succ k =>
    have hk1 : p (k + 1) = 0 := hp (k + 1) (by omega)
    by_cases hk0 : n < 2 * (k + 1)
    · simp [advance, stay, birth, shift, hk1, hp k hk0]
    · have hn : n = 2 * (k + 1) := by omega
      have he : (n : ℝ) - 2 * ((k : ℝ) + 1) = 0 := by exact_mod_cast (show (n : ℤ) - 2 * ((k : ℤ) + 1) = 0 by omega)
      simp [advance, stay, birth, shift, hk1, he]

lemma advance_nonneg {n : ℕ} {d : ℝ} {p : Mass}
    (hn : 0 < n) (hd : (n : ℝ) ≤ d) (hp : IsLaw n p) :
    ∀ k, 0 ≤ advance n d p k := by
  have hd0 : 0 < d := lt_of_lt_of_le (by exact_mod_cast hn) hd
  have hb : ∀ k, 0 ≤ birth n d p k := by
    intro k
    by_cases h : n < 2 * (k + 1)
    · simp [birth, hp.2.1 k h]
    · apply mul_nonneg _ (hp.1 k)
      apply div_nonneg _ hd0.le
      have : 2 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast (Nat.le_of_not_gt h)
      linarith
  have hs : ∀ k, 0 ≤ stay n d p k := by
    intro k
    apply mul_nonneg _ (hp.1 k)
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
    have h : ((n : ℝ) - 2 * ((k : ℝ) + 1)) / d ≤ 1 := by
      apply (div_le_one hd0).2
      linarith
    linarith
  intro k
  cases k with
  | zero => simpa [advance, shift] using hs 0
  | succ k => exact add_nonneg (hs (k + 1)) (hb k)

lemma advance_mass {n : ℕ} {d : ℝ} {p : Mass} (hp : Supported n p) :
    mass (n + 1) (advance n d p) = mass n p := by
  have hz : stay n d p (n + 1) = 0 := by
    simp [stay, support_zero hp (by omega : n < n + 1)]
  calc
    mass (n + 1) (advance n d p) =
        mass (n + 1) (stay n d p) + mass (n + 1) (shift (birth n d p)) := by
          simp [mass, advance, Finset.sum_add_distrib]
    _ = mass n (stay n d p) + mass n (birth n d p) := by
          rw [mass_succ, hz, add_zero, mass_shift]
    _ = mass n p := by
          simp only [mass, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [stay, birth]
          ring

theorem advance_law {n : ℕ} {d : ℝ} {p : Mass}
    (hn : 0 < n) (hd : (n : ℝ) ≤ d) (hp : IsLaw n p) :
    IsLaw (n + 1) (advance n d p) := by
  exact ⟨advance_nonneg hn hd hp, advance_support hp.2.1,
    (advance_mass hp.2.1).trans hp.2.2⟩

lemma point0_law : IsLaw 2 (point 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp [point]; split_ifs <;> norm_num
  · intro k hk
    have h : k ≠ 0 := by omega
    simp [point, h]
  · norm_num [mass, point, Finset.sum_range_succ]

lemma point1_law : IsLaw 4 (point 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp [point]; split_ifs <;> norm_num
  · intro k hk
    have h : k ≠ 1 := by omega
    simp [point, h]
  · norm_num [mass, point, Finset.sum_range_succ]

theorem rootY_law (t : ℕ) : IsLaw (t + 2) (rootY t) := by
  induction t with
  | zero => exact point0_law
  | succ t ih =>
    simpa [rootY, Nat.add_assoc] using advance_law (by omega : 0 < t + 2) le_rfl ih

theorem unrootY_law (t : ℕ) : IsLaw (t + 4) (unrootY t) := by
  induction t with
  | zero => exact point1_law
  | succ t ih =>
    simpa [unrootY, Nat.add_assoc] using advance_law (by omega : 0 < t + 4) le_rfl ih

theorem rootP_law (t : ℕ) : IsLaw (t + 2) (rootP t) := by
  induction t with
  | zero => exact point0_law
  | succ t ih =>
    have hd : ((t + 2 : ℕ) : ℝ) ≤ 2 * ((t : ℝ) + 2) - 1 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
    simpa [rootP, Nat.add_assoc] using advance_law (by omega : 0 < t + 2) hd ih

theorem unrootP_law (t : ℕ) : IsLaw (t + 4) (unrootP t) := by
  induction t with
  | zero => exact point1_law
  | succ t ih =>
    have hd : ((t + 4 : ℕ) : ℝ) ≤ 2 * ((t : ℝ) + 4) - 3 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
    simpa [unrootP, Nat.add_assoc] using advance_law (by omega : 0 < t + 4) hd ih

end CherryTV
