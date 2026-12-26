import RootOptimization.Population

set_option autoImplicit false

namespace RootOptimization

theorem count_cons (x : Fin 3) (xs : List (Fin 3)) (q : Fin 3) :
    count (x :: xs) q = count xs q + if x = q then 1 else 0 := by
  by_cases h : x = q <;> simp [count, h, Nat.add_comm]

theorem count_le_length (xs : List (Fin 3)) (q : Fin 3) :
    count xs q ≤ xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      rw [count_cons]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem count_eq_length_iff (xs : List (Fin 3)) (q : Fin 3) :
    count xs q = xs.length ↔ ∀ x ∈ xs, x = q := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      rw [count_cons]
      by_cases h : x = q
      · simp [h, ih]
      · have hle := count_le_length xs q
        simp only [h, if_false, Nat.add_zero, List.length_cons]
        constructor
        · intro he
          omega
        · intro hall
          exact (h (hall x (by simp))).elim

theorem sample_balanced (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 0 = xs.length + 3 * count xs q := by
  induction xs with
  | nil => simp [sampleScore, count]
  | cons x xs ih =>
      change best q 0 x + sampleScore xs q 0 = _
      rw [ih, count_cons, best_balanced]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem sample_pendant (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5)
    (hr : r ≠ 0) : sampleScore xs q r = 3 * xs.length + count xs q := by
  induction xs with
  | nil => simp [sampleScore, count]
  | cons x xs ih =>
      change best q r x + sampleScore xs q r = _
      rw [ih, count_cons, best_pendant q x r hr]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem sample_root_gap (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 1 = sampleScore xs q 0 + 2 * (xs.length - count xs q) := by
  rw [sample_balanced, sample_pendant xs q 1 (by decide)]
  have h := count_le_length xs q
  omega

theorem sample_score_bound (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) :
    sampleScore xs q r ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [sampleScore]
  | cons x xs ih =>
      change best q r x + sampleScore xs q r ≤ _
      have h := best_le_four q x r
      simp only [List.length_cons]
      omega

theorem sample_balanced_max_iff (xs : List (Fin 3)) (q : Fin 3) :
    SampleMaximizer xs q 0 ↔ ∀ x ∈ xs, x = q := by
  constructor
  · intro hm
    apply (count_eq_length_iff xs q).mp
    have h := hm q 1
    rw [sample_balanced, sample_pendant xs q 1 (by decide)] at h
    have hle := count_le_length xs q
    omega
  · intro hall g s
    have hc := (count_eq_length_iff xs q).mpr hall
    rw [sample_balanced, hc]
    have h := sample_score_bound xs g s
    omega

theorem ofFn_balanced_max_iff {m : ℕ} (xs : Fin m → Fin 3) (q : Fin 3) :
    SampleMaximizer (List.ofFn xs) q 0 ↔ xs = (fun _ => q) := by
  rw [sample_balanced_max_iff]
  constructor
  · intro hall
    funext i
    exact hall (xs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro rfl x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact hi.symm

theorem law_nonnegative {m : ℕ} (p : Fin 3 → ℝ) (hp : IsProbability p)
    (xs : Fin m → Fin 3) : 0 ≤ law p xs := by
  exact Finset.prod_nonneg (fun i _ => hp.1 (xs i))

theorem law_normalized (p : Fin 3 → ℝ) (hp : IsProbability p) (m : ℕ) :
    ∑ xs : Fin m → Fin 3, law p xs = 1 := by
  simpa [law, hp.2] using (Fintype.sum_pow p m).symm

theorem balanced_success_mass (p : Fin 3 → ℝ) (q : Fin 3) (m : ℕ) :
    eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0) = (p q) ^ m := by
  classical
  unfold eventMass
  simp_rw [ofFn_balanced_max_iff]
  rw [Finset.sum_eq_single (fun _ : Fin m => q)]
  · simp [law]
  · intro xs _ hne
    simp [hne]
  · simp

theorem balanced_success_tends_zero (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (hq : p q < 1) :
    Filter.Tendsto (fun m : ℕ => eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0)) Filter.atTop (nhds 0) := by
  simp_rw [balanced_success_mass]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (hp.1 q) hq

end RootOptimization
