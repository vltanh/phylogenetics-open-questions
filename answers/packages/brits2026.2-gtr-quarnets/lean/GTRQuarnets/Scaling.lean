module

public import GTRQuarnets.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

namespace Arm

theorem at_most_one {a : Arm d} (ha : a.strict) (i : Mode d) : a.val i ≤ 1 := by
  by_cases hi : i = 0
  · rw [hi, a.unit]
  · exact (ha i hi).le

theorem comp_strict {a b : Arm d} (ha : a.strict) (hb : b.strict) : (a.comp b).strict := by
  intro i hi
  exact (mul_lt_of_lt_one_right (a.pos i) (hb i hi)).trans (ha i hi)

theorem mix_strict {a b : Arm d} (ha : a.strict) (hb : b.strict)
    {w : ℝ} (lo : 0 < w) (hi : w < 1) : (a.mix b w lo hi).strict := by
  intro i hi'
  have h := add_lt_add (mul_lt_of_lt_one_right lo (ha i hi'))
    (mul_lt_of_lt_one_right (sub_pos.mpr hi) (hb i hi'))
  exact h.trans_eq (by ring)

theorem scale_edge (a b c e : Arm d) (T : Quarnet d) :
    EdgeTest (scale a b c e T) ↔ EdgeTest T := by
  have eq (i j k l : Mode d) :
      (∑ h, scale a b c e T i j h 0 * scale a b c e T h 0 k l /
        scale a b c e T h 0 h 0) =
      a.val i * b.val j * c.val k * e.val l * ∑ h, T i j h 0 * T h 0 k l / T h 0 h 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [scale, b.unit, e.unit, mul_one]
    have ha := a.pos h
    have hc := c.pos h
    by_cases hz : T h 0 h 0 = 0
    · simp [hz]
    · field_simp
  unfold EdgeTest
  simp only [eq]
  have nz (i j k l : Mode d) : a.val i * b.val j * c.val k * e.val l ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (a.pos i) (b.pos j)) (c.pos k)) (e.pos l)).ne'
  simp only [scale, mul_right_inj' (nz _ _ _ _)]

theorem scale_cross (a b c e : Arm d) (T : Quarnet d) :
    crossing (scale a b c e T) = scale a c b e (crossing T) := by
  funext i j k l
  unfold scale crossing
  ring

theorem scale_flip (a b c e : Arm d) (T : Quarnet d) :
    flipRight (scale a b c e T) = scale a b e c (flipRight T) := by
  funext i j k l
  unfold scale flipRight
  ring

theorem scale_unique (a b c e : Arm d) (T : Quarnet d) :
    UniqueEdge (scale a b c e T) ↔ UniqueEdge T := by
  simp only [UniqueEdge, scale_flip, scale_cross, scale_edge]

end Arm

theorem stationary_pairs (h : stationaryBasis pi phi) : UnitPairs (productMoment pi phi) := by
  refine ⟨productMoment_zero h, ?_, ?_⟩
  · intro i k
    rw [productMoment_cycle, productMoment_zero h]
    simp only [eq_comm]
  · intro j k
    rw [productMoment_cycle, productMoment_cycle, productMoment_zero h]

theorem tree_unique (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (a b c e x : Arm d) (hx : x.strict) :
    UniqueEdge (Arm.scale a b c e (contract (productMoment pi phi) (productMoment pi phi) x.val)) := by
  rw [Arm.scale_unique]
  obtain ⟨i, _, hi, _⟩ := distinct_modes hd
  exact nonunit_unique (stationary_pairs h) (stationary_pairs h) x.unit x.pos ⟨i, (hx i hi).ne⟩

end GTRQuarnets
