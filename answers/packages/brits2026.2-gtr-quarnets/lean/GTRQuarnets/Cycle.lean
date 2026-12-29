module

public import GTRQuarnets.Scaling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

theorem four_cycle_middle_strict (b c A B : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let score := middleScores b c A B
    score.2.1 < score.1 ∧ score.2.1 < score.2.2 := by
  simp only [middleScores, add_lt_add_iff_right, add_lt_add_iff_left]
  constructor
  · rw [lt_div_iff₀ hb]
    exact (mul_lt_of_lt_one_right (mul_pos hA hb) hb1).trans (mul_lt_of_lt_one_right hA hb1)
  · rw [lt_div_iff₀ hc]
    exact (mul_lt_of_lt_one_right (mul_pos hB hc) hc1).trans (mul_lt_of_lt_one_right hB hc1)

theorem cycle_middle {Y : Type} {q : Y → Y → ℝ} {u w v z : Y} (h : CyclePairs q u w v z) :
    Middle q u w v z := by
  obtain ⟨x, y, t, b, c, A, B, hx, hy, ht, hb, hb1, hc, hc1, hA, hB, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  have hs := four_cycle_middle_strict b c A B hb hb1 hc hc1 hA hB
  simp only [middleScores] at hs
  have pos : 0 < x * y * t * b * c := by positivity
  unfold Middle
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  constructor
  · convert mul_lt_mul_of_pos_left hs.1 pos using 1
    · ring
    · field_simp
  · convert mul_lt_mul_of_pos_left hs.2 pos using 1
    · ring
    · field_simp

theorem middle_incompatible {Y : Type} {q : Y → Y → ℝ}
    {u w v z : Y} (h : Middle q u w v z) :
    ¬ Middle q w u v z ∧ ¬ Middle q u v w z := by
  refine ⟨fun g => lt_asymm h.1 g.1, ?_⟩
  intro g
  have g' := g.2
  exact lt_asymm h.2 g'

theorem middle_switch {Y : Type} {q : Y → Y → ℝ}
    (sym : ∀ a b, q a b = q b a) {u w v z : Y} :
    Middle q u w v z ↔ Middle q v w u z := by
  unfold Middle
  rw [sym v u, sym v w, sym w u]
  exact and_comm

end GTRQuarnets
