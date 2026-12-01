import NormalizedSP.Bounds

namespace NormalizedSP

theorem best_le_iff (cap k : ℕ) (hk : k < cap) (xs : List ℕ) :
    best cap xs ≤ k ↔ ∃ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp [best]; omega
  | cons x xs ih =>
      simp only [best, min_le_iff, List.mem_cons, exists_eq_or_imp]
      exact or_congr Iff.rfl ih

/-- Exact correctness of the capped finite Bellman recurrence, including dead ends. -/
theorem bellman_correct {S : Type*} (P : FiniteProblem S) (cap fuel k : ℕ)
    (hk : k < cap) (s : S) :
    bellman P cap fuel s ≤ k ↔ ∃ c n, Path P s c n ∧ c ≤ k ∧ n ≤ fuel := by
  induction fuel generalizing s k with
  | zero =>
      by_cases ht : P.terminal s = true
      · simp only [bellman, ht, Bool.true_eq, ↓reduceIte]
        constructor
        · intro _
          exact ⟨0, 0, Path.stop ht, Nat.zero_le _, le_rfl⟩
        · intro _
          exact Nat.zero_le _
      · have hf : P.terminal s = false := by cases h : P.terminal s <;> simp_all
        simp only [bellman, hf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          omega
        · rintro ⟨c, n, hp, _, hn⟩
          cases hp with
          | stop h => simp [hf] at h
          | step _ _ _ => omega
  | succ fuel ih =>
      by_cases ht : P.terminal s = true
      · simp only [bellman, ht, Bool.true_eq, ↓reduceIte]
        constructor
        · intro _
          exact ⟨0, 0, Path.stop ht, Nat.zero_le _, Nat.zero_le _⟩
        · intro _
          exact Nat.zero_le _
      · have hf : P.terminal s = false := by cases h : P.terminal s <;> simp_all
        rw [bellman, if_neg (by simpa using hf), best_le_iff cap k hk]
        constructor
        · rintro ⟨v, hv, hvk⟩
          obtain ⟨⟨a, t⟩, hmove, rfl⟩ := List.mem_map.mp hv
          change a + bellman P cap fuel t ≤ k at hvk
          have ha : a ≤ k := by omega
          have hchild : bellman P cap fuel t ≤ k - a := by omega
          obtain ⟨c, n, hp, hck, hnf⟩ := (ih (k - a) (by omega) t).mp hchild
          refine ⟨a + c, n + 1, Path.step hf hmove hp, ?_, ?_⟩ <;> omega
        · rintro ⟨c, n, hp, hck, hnf⟩
          cases hp with
          | stop h => simp [hf] at h
          | @step _ t a c n _ hmove htail =>
              have hc : c < cap := by omega
              have hd := (ih c hc t).mpr ⟨c, n, htail, le_rfl, by omega⟩
              refine ⟨a + bellman P cap fuel t, ?_, ?_⟩
              · exact List.mem_map.mpr ⟨(a, t), hmove, rfl⟩
              · omega

/-- Discarding states cannot introduce a path. -/
theorem path_simulation {S : Type*} (P Q : FiniteProblem S)
    (ht : ∀ s, P.terminal s = true → Q.terminal s = true)
    (hn : ∀ s, P.terminal s = false → Q.terminal s = false)
    (hm : ∀ s e, e ∈ P.moves s → e ∈ Q.moves s)
    {s : S} {c n : ℕ} (h : Path P s c n) : Path Q s c n := by
  induction h with
  | stop h => exact Path.stop (ht _ h)
  | step hstop hmove htail ih => exact Path.step (hn _ hstop) (hm _ _ hmove) ih

def stateCount (n q B : ℕ) : ℕ := (n + 1) * (2 * B + 1) ^ (q - 1)

def transitionWork (n q B : ℕ) : ℕ :=
  stateCount n q B * (2 ^ q - 1) * (q * q)

theorem state_count_as_card (n q B : ℕ) :
    Fintype.card (Fin (n + 1) × (Fin (q - 1) → Fin (2 * B + 1))) =
      stateCount n q B := by simp [stateCount]

theorem work_bound_from_classes (n q B : ℕ) (hq : 1 ≤ q) (hb : q ≤ 2 * B + 1) :
    transitionWork n q B ≤
      (n + 1) * (2 * B + 1) ^ (2 * B) *
        2 ^ (2 * B + 1) * ((2 * B + 1) * (2 * B + 1)) := by
  have hpow : (2 * B + 1) ^ (q - 1) ≤ (2 * B + 1) ^ (2 * B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmask : 2 ^ q - 1 ≤ 2 ^ (2 * B + 1) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hb)
  have hsq : q * q ≤ (2 * B + 1) * (2 * B + 1) := Nat.mul_le_mul hb hb
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left (n + 1) hpow) hmask) hsq

end NormalizedSP
