import PathCubics.Defs

namespace PathCubics

/-- Ordered pairs of nonnegative loop counts with sum below `L` are
parameterized by their smaller entry. -/
def lowEquiv (L s : ℕ) (hs : s < L) : Pair L s ≃ Fin (pairCount s) where
  toFun p := ⟨p.1.1.val, by
    have h₁ := p.2.1
    have h₂ := p.2.2
    simp only [pairCount]
    omega⟩
  invFun i := ⟨(⟨i.val, by have := i.isLt; simp only [pairCount] at this; omega⟩,
      ⟨s - i.val, by omega⟩), by
    have := i.isLt
    simp only [pairCount] at this
    constructor <;> simp only [Fin.le_def] <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · have := p.2.2; dsimp; omega
  right_inv i := by apply Fin.ext; rfl

/-- Reflection of a pair about `L-1` turns the high-sum component into a
low-sum component. The inverse has entries `s+1+j` and `L-1-j`. -/
def highEquiv (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Pair L (L + s) ≃ Fin (pairCount (L - 2 - s)) where
  toFun p := ⟨L - 1 - p.1.2.val, by
    have h₁ := p.2.1
    have h₂ := p.2.2
    have h₃ := p.1.1.isLt
    have h₄ := p.1.2.isLt
    simp only [pairCount]
    omega⟩
  invFun j := ⟨(⟨s + 1 + j.val, by
      have := j.isLt; simp only [pairCount] at this; omega⟩,
      ⟨L - 1 - j.val, by omega⟩), by
    have := j.isLt
    simp only [pairCount] at this
    constructor <;> simp only [Fin.le_def] <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    all_goals
      have h₁ := p.2.1
      have h₂ := p.2.2
      have h₃ := p.1.1.isLt
      have h₄ := p.1.2.isLt
      dsimp
      omega
  right_inv j := by
    apply Fin.ext
    have := j.isLt
    simp only [pairCount] at this
    dsimp
    omega

theorem low_card (L s : ℕ) (hs : s < L) :
    Fintype.card (Pair L s) = pairCount s := by
  exact (Fintype.card_congr (lowEquiv L s hs)).trans (Fintype.card_fin _)

theorem high_card (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Fintype.card (Pair L (L+s)) = pairCount (L-2-s) := by
  exact (Fintype.card_congr (highEquiv L s hL hs)).trans (Fintype.card_fin _)

theorem bridge_card (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Fintype.card (Bridge L s) = pairCount s * pairCount (L-2-s) := by
  rw [Fintype.card_prod, low_card L s (by omega), high_card L s hL hs]

theorem low_entries_le {L s : ℕ} (p : Pair L s) :
    p.1.1.val ≤ s ∧ p.1.2.val ≤ s := by
  have := p.2.2
  omega

theorem high_entries_gt {L s : ℕ} (p : Pair L (L+s)) :
    s < p.1.1.val ∧ s < p.1.2.val := by
  have := p.2.2
  have := p.1.1.isLt
  have := p.1.2.isLt
  omega

theorem pairCount_eq_one (t : ℕ) : pairCount t = 1 ↔ t ≤ 1 := by
  unfold pairCount
  omega

theorem bridge_forced_iff (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Fintype.card (Bridge L s) = 1 ↔ s ≤ 1 ∧ L - 2 - s ≤ 1 := by
  rw [bridge_card L s hL hs]
  constructor
  · intro h
    exact ⟨(pairCount_eq_one _).1 (Nat.eq_one_of_mul_eq_one_right h),
      (pairCount_eq_one _).1 (Nat.eq_one_of_mul_eq_one_left h)⟩
  · rintro ⟨ha, hb⟩
    rw [(pairCount_eq_one _).2 ha, (pairCount_eq_one _).2 hb]

end PathCubics
