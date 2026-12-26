import RootOptimization.Quartet

set_option autoImplicit false

namespace RootOptimization

theorem probability_le_one (p : Fin 3 → ℝ) (hp : IsProbability p) (q : Fin 3) :
    p q ≤ 1 := by
  calc
    p q ≤ ∑ g : Fin 3, p g :=
      Finset.single_le_sum (fun g _ => hp.1 g) (Finset.mem_univ q)
    _ = 1 := hp.2

theorem expected_balanced (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 0 = 1 + 3 * p q := by
  have h : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp
  fin_cases q <;>
    simp [expected, best_table, Fin.sum_univ_succ] <;> linarith

theorem expected_pendant (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) (r : Fin 5) (hr : r ≠ 0) : expected p q r = 3 + p q := by
  have h : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp
  fin_cases q <;>
    simp [expected, best_table, hr, Fin.sum_univ_succ] <;> linarith

theorem expected_bound (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) : expected p q r ≤ 3 + p q := by
  by_cases hr : r = 0
  · subst r
    rw [expected_balanced p hp.2 q]
    have h := probability_le_one p hp q
    linarith
  · rw [expected_pendant p hp.2 q r hr]

theorem expected_root_gap (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 1 - expected p q 0 = 2 * (1 - p q) := by
  rw [expected_balanced p hp q, expected_pendant p hp q 1 (by decide)]
  ring

theorem maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ (r ≠ 0 ∨ p q = 1) := by
  constructor
  · intro hm
    have hb := expected_bound p hp q r
    have hmodal : IsModal p q := by
      intro g
      have h := hm g 1
      rw [expected_pendant p hp.2 g 1 (by decide)] at h
      linarith
    refine ⟨hmodal, ?_⟩
    by_cases hr : r = 0
    · subst r
      right
      have h := hm q 1
      rw [expected_balanced p hp.2 q,
        expected_pendant p hp.2 q 1 (by decide)] at h
      have hle := probability_le_one p hp q
      linarith
    · exact Or.inl hr
  · rintro ⟨hmodal, hr | hq⟩
    · intro g s
      rw [expected_pendant p hp.2 q r hr]
      have h := expected_bound p hp g s
      have hm := hmodal g
      linarith
    · intro g s
      have h := expected_bound p hp g s
      have hm := hmodal g
      by_cases hr : r = 0
      · subst r
        rw [expected_balanced p hp.2 q]
        linarith
      · rw [expected_pendant p hp.2 q r hr]
        linarith

theorem nondegenerate_maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (hnd : ∀ g, p g < 1) (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ r ≠ 0 := by
  rw [maximizer_iff p hp q r]
  have hne : p q ≠ 1 := ne_of_lt (hnd q)
  simp [hne]

end RootOptimization
