module
public import ModeLoss.Defs
public section

namespace ModeLoss
open scoped BigOperators

/-- The randomized-report form of the extra-row budget. -/
theorem randomDomination {Y : Type*} [Fintype Y] [Nonempty Y]
    (h ell : Y → ℝ) (c : ℝ) (hc : 0 < c) :
    (∑ y, max 0 (c + h y - ell y)) ≤ c ↔
    ∃ q : Y → ℝ, Probability q ∧ ∀ y, h y + c * (1 - q y) ≤ ell y := by
  classical
  constructor
  · intro budget
    let d : Y → ℝ := fun y => max 0 (c + h y - ell y) / c
    have d_nonneg (y) : 0 ≤ d y := div_nonneg (le_max_left _ _) hc.le
    have d_sum : (∑ y, d y) ≤ 1 := by
      simp only [d, ← Finset.sum_div]
      exact (div_le_iff₀ hc).2 (by simpa using budget)
    let first : Y := Classical.choice inferInstance
    let q : Y → ℝ := fun y => d y + if y = first then 1 - ∑ x, d x else 0
    have d_le_q (y) : d y ≤ q y := by
      dsimp [q]
      split_ifs
      · linarith
      · simp
    refine ⟨q, ⟨fun y => (d_nonneg y).trans (d_le_q y), ?_⟩, ?_⟩
    · simp [q, Finset.sum_add_distrib]
    · intro y
      have rank : c + h y - ell y ≤ c * q y := calc
        c + h y - ell y ≤ max 0 (c + h y - ell y) := le_max_right _ _
        _ = d y * c := by simp [d, hc.ne']
        _ ≤ q y * c := mul_le_mul_of_nonneg_right (d_le_q y) hc.le
        _ = c * q y := mul_comm _ _
      linarith
  · rintro ⟨q, ⟨q_nonneg, q_sum⟩, hq⟩
    calc
      (∑ y, max 0 (c + h y - ell y)) ≤ ∑ y, c * q y := by
        apply Finset.sum_le_sum
        intro y hy
        exact max_le (mul_nonneg hc.le (q_nonneg y)) (by linarith [hq y])
      _ = c := by rw [← Finset.mul_sum, q_sum, mul_one]

/-- The square block and extra-row budgets suffice to preserve every mode. -/
theorem preserves_of_blockBudget {Y U : Type*} [Fintype Y] [DecidableEq Y]
    (L : Sum Y U → Y → ℝ) (hBudget : BlockBudget L) : Preserves L := by
  obtain ⟨c, c_nonneg, block, budget⟩ := hBudget
  intro p hp i hi a
  let diagonal : ℝ := ∑ y, p y * L (.inl y) y
  have ordinary (j : Y) : risk L p (.inl j) = diagonal + c * (1 - p j) := by
    have error_sum : (∑ y, p y * (if j = y then 0 else c)) =
        (∑ y, (p y * c - if j = y then p j * c else 0)) := by
      apply Finset.sum_congr rfl
      intro y hy
      split_ifs with h
      · subst y
        ring
      · simp
    unfold risk
    have expand : (∑ y, p y * L (.inl j) y) =
        ∑ y, p y * (L (.inl y) y + (if j = y then 0 else c)) :=
      Finset.sum_congr rfl (fun y _ => congrArg (p y * ·) (block j y))
    rw [expand]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [error_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]
    simpa [diagonal] using (show diagonal + (c - p j * c) =
      diagonal + c * (1 - p j) by ring)
  cases a with
  | inl j =>
      rw [ordinary, ordinary]
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_left (hi j) 1) c_nonneg
      linarith
  | inr u =>
      let z : Y → ℝ := fun y => c + L (.inl y) y - L (.inr u) y
      have weighted : (∑ y, p y * z y) ≤ p i * c := calc
        (∑ y, p y * z y) ≤ ∑ y, p i * max 0 (z y) := by
          apply Finset.sum_le_sum
          intro y hy
          exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hp.1 y)).trans
            (mul_le_mul_of_nonneg_right (hi y) (le_max_left _ _))
        _ ≤ p i * c := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (budget u) (hp.1 i)
      have weighted_eq : (∑ y, p y * z y) = c + diagonal - risk L p (.inr u) := by
        simp only [z, diagonal, risk, mul_sub, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
      rw [weighted_eq] at weighted
      rw [ordinary]
      linarith

end ModeLoss
