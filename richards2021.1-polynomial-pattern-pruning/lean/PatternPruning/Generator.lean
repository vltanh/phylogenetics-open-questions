import PatternPruning.Defs

set_option autoImplicit false

namespace PatternPruning

theorem counts_injective {n : ℕ} : Function.Injective (@counts n) := by
  intro s t h
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Counts.one h))
    (Prod.ext (Fin.ext (congrArg Counts.two h)) (Fin.ext (congrArg Counts.three h)))

@[simp] theorem counts_ofCounts (n : ℕ) (s : Counts) (h : degree s ≤ n) :
    counts (ofCounts n s h) = s := by cases s; rfl

theorem grade_le {n : ℕ} (s : State n) : grade s ≤ n := s.property

theorem state_card_le (n : ℕ) : Fintype.card (State n) ≤ (n+1)^3 := by
  calc
    Fintype.card (State n) ≤
        Fintype.card (Fin (n+1) × Fin (n+1) × Fin (n+1)) := Fintype.card_subtype_le _
    _ = (n+1)^3 := by simp; ring

theorem degree_plus (s t : Counts) :
    degree (plusCounts s t) = degree s + degree t := by
  simp only [degree, plusCounts]
  omega

/-- Each merger with nonzero multiplicity removes one or two nonzero charges. -/
theorem move_lowers (s : Counts) (a : Fin 6)
    (h : 0 < (rawMoves s a).1) : degree (rawMoves s a).2 < degree s := by
  fin_cases a
  · simp only [rawMoves, Matrix.cons_val_zero] at h ⊢
    have htwo : 2 ≤ s.one := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have htwo : 2 ≤ s.two := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have htwo : 2 ≤ s.three := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have hpos := mul_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have hpos := mul_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have hpos := mul_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega

/-- The six merger multiplicities account for every unordered pair. -/
theorem sum_move_weights (s : Counts) :
    (∑ a : Fin 6, ((rawMoves s a).1 : ℝ)) = ((degree s).choose 2 : ℝ) := by
  simp [rawMoves, Fin.sum_univ_succ, degree, Nat.cast_choose_two]
  ring

theorem lambda_succ (c r : ℝ) (k : ℕ) :
    lambda c r (k+1) = lambda c r k + c*k + r := by
  simp [lambda, Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem lambda_strictMono (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    StrictMono (lambda c r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [lambda_succ]
  have hmul : 0 ≤ c*(k : ℝ) := mul_nonneg hc (Nat.cast_nonneg k)
  linarith

theorem generator_diagonal (n : ℕ) (c r : ℝ) (s : State n) :
    generator n c r s s = -lambda c r (grade s) := by
  have hz : ∀ a : Fin 6,
      (if (rawMoves (counts s) a).2 = counts s then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) = 0 := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      have hne : (rawMoves (counts s) a).2 ≠ counts s := by
        intro heq
        rw [heq] at hlow
        exact (lt_irrefl _ hlow)
      simp [hne]
  simp [generator, hz]

theorem generator_upper_zero (n : ℕ) (c r : ℝ) (s t : State n)
    (hne : s ≠ t) (hle : grade s ≤ grade t) : generator n c r s t = 0 := by
  have hz : ∀ a : Fin 6,
      (if (rawMoves (counts s) a).2 = counts t then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) = 0 := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      have hne' : (rawMoves (counts s) a).2 ≠ counts t := by
        intro heq
        rw [heq] at hlow
        exact (not_lt_of_ge hle hlow)
      simp [hne']
  simp [generator, hne, hz]

theorem generator_offdiag_nonneg (n : ℕ) (c r : ℝ) (hc : 0 ≤ c)
    (s t : State n) (hne : s ≠ t) : 0 ≤ generator n c r s t := by
  simp only [generator, if_neg hne, sub_zero]
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> positivity

theorem sum_generator_row (n : ℕ) (c r : ℝ) (s : State n) :
    (∑ t : State n, generator n c r s t) = -r * grade s := by
  have hmove : ∀ a : Fin 6,
      (∑ t : State n, if (rawMoves (counts s) a).2 = counts t then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) =
        c * ((rawMoves (counts s) a).1 : ℝ) := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      let z : State n := ofCounts n (rawMoves (counts s) a).2
        (Nat.le_trans (Nat.le_of_lt hlow) (grade_le s))
      have hz : counts z = (rawMoves (counts s) a).2 := counts_ofCounts _ _ _
      have heq : ∀ t : State n,
          (rawMoves (counts s) a).2 = counts t ↔ t = z := by
        intro t
        rw [← hz]
        exact ⟨fun h => (counts_injective h).symm, fun h => by rw [h]⟩
      simp [heq]
  simp only [generator, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [hmove]
  rw [← Finset.mul_sum, sum_move_weights]
  simp [lambda, grade]
  ring

end PatternPruning
