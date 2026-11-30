import ReachableNJ.Force

namespace ReachableNJ

theorem amplitude_positive {n : ℕ} (s : Schedule n) : 1 ≤ amplitude s := by
  induction s with
  | done n => simp [amplitude]
  | @join k hk e f tail ih =>
    simp only [amplitude]
    nlinarith

theorem steps_bound {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) : steps s ≤ n - 4 := by
  revert hn
  induction s with
  | done n => intro hn; simp [steps]
  | @join k hk e f tail ih =>
    intro hn
    have h := ih (by omega)
    simp only [steps]
    omega

theorem amplitude_bound {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) :
    amplitude s ≤ (8 * n) ^ steps s := by
  revert hn
  induction s with
  | done n => intro hn; simp [amplitude, steps]
  | @join k hk e f tail ih =>
    intro hn
    have h := ih (by omega)
    simp only [amplitude, steps]
    calc
      8 * (k + 2) * amplitude tail ≤
          8 * (k + 2) * (8 * (k + 1)) ^ steps tail := Nat.mul_le_mul_left _ h
      _ ≤ 8 * (k + 2) * (8 * (k + 2)) ^ steps tail := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) _
      _ = (8 * (k + 2)) ^ (steps tail + 1) := by rw [pow_succ]; ring

theorem realizes_pendant_iff {n : ℕ} (s : Schedule n) (D : Matrix (Fin n))
    (a : Fin n → ℚ) : Realizes s (pendant D a) ↔ Realizes s D := by
  induction s generalizing D a with
  | done n => rfl
  | @join k hk e f tail ih =>
    simp only [Realizes, pull_pendant, forces_pendant_iff, reduce_pendant]
    exact and_congr Iff.rfl (ih _ _)

theorem schedule_realization {n : ℕ} (s : Schedule n) :
    ∃ D : Matrix (Fin n), HollowSymmetric D ∧
      Bounded D (amplitude s : ℚ) ∧ Realizes s D := by
  induction s with
  | done n =>
    refine ⟨fun _ _ => 0, ?_, ?_, trivial⟩
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · simp [Bounded, amplitude]
  | @join k hk e f tail ih =>
    obtain ⟨D, hD, hbD, hrD⟩ := ih
    let E : Matrix (Option (Fin k)) := pull f D
    let B : ℚ := amplitude tail
    let M : ℚ := 8 * ((k : ℚ) + 2) * B
    have hB : 1 ≤ B := by exact_mod_cast amplitude_positive tail
    have hkq : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hM : B ≤ M := by
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℚ) ≤ 8 * ((k : ℚ) + 2) by linarith) (show 0 ≤ B by linarith)
      simpa only [one_mul] using hmul
    have hE : HollowSymmetric E := hollow_pull f D hD
    have hbE : Bounded E B := bounded_pull f D B hbD
    have hcast : M = (amplitude (Schedule.join hk e f tail) : ℚ) := by
      simp [M, B, amplitude, Nat.cast_mul, Nat.cast_add]
    let X : Matrix (Fin (k + 2)) := pull e (expand E M)
    refine ⟨X, hollow_pull e _ (hollow_expand E M hE), ?_, ?_⟩
    · rw [← hcast]
      exact bounded_pull e _ M (bounded_expand E B M (by linarith) hM hbE)
    · change Forces (pull e.symm (pull e (expand E M))) ∧
        Realizes tail (pull f.symm (reduce (pull e.symm (pull e (expand E M)))))
      rw [pull_pull]
      refine ⟨?_, ?_⟩
      · simpa [M] using forces_expand E B (by simpa using hk) hB hE hbE
      · rw [reduce_expand E M hE, pull_pendant]
        have hback : pull f.symm E = D := pull_pull f D
        rw [hback]
        exact (realizes_pendant_iff tail D _).mpr hrD

theorem strict_metric_realization {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) :
    ∃ D : Matrix (Fin n), StrictMetric D ∧ Realizes s D ∧
      (∀ i j, i ≠ j → 2 * (amplitude s : ℚ) + 1 ≤ D i j ∧
        D i j ≤ 4 * (amplitude s : ℚ) + 1) ∧
      amplitude s ≤ (8 * n) ^ steps s ∧ steps s ≤ n - 4 := by
  obtain ⟨D, hD, hb, hr⟩ := schedule_realization s
  let B : ℚ := amplitude s
  let a : Fin n → ℚ := fun _ => (3 * B + 1) / 2
  have hB : 0 ≤ B := by positivity
  refine ⟨pendant D a, metricize D B hB hD hb,
    (realizes_pendant_iff s D a).mpr hr, ?_, amplitude_bound s hn, steps_bound s hn⟩
  intro i j hij
  have h := hb i j
  simp only [pendant, if_neg hij]
  dsimp [a, B]
  constructor <;> linarith

end ReachableNJ
