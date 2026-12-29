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

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem recover_three (a b c : Arm d) {T : Trinet d} (hT : UnitPairs T) :
    recoverLeft (scaleThree a b c T) = a.val ∧
    recoverRight (scaleThree a b c T) = b.val ∧
    recoverLast (scaleThree a b c T) = c.val := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simpa [recoverLeft, scaleThree, a.unit, b.unit, c.unit, hT.1, hT.2.1, hT.2.2] using
      recover_arm (a.pos i) (b.pos i) (c.pos i)
  · funext i
    simpa [recoverRight, scaleThree, a.unit, b.unit, c.unit, hT.1, hT.2.1, hT.2.2,
      mul_comm (a.val i) (b.val i)] using recover_arm (b.pos i) (a.pos i) (c.pos i)
  · funext i
    simpa [recoverLast, scaleThree, a.unit, b.unit, c.unit, hT.1, hT.2.1, hT.2.2,
      mul_comm (a.val i) (c.val i), mul_comm (b.val i) (c.val i)] using
      recover_arm (c.pos i) (a.pos i) (b.pos i)

theorem star_iff (C : Trinet d) (a b c : Arm d) {T : Trinet d} (hT : UnitPairs T) :
    StarTest C (scaleThree a b c T) ↔ T = C := by
  obtain ⟨hu, hv, hz⟩ := recover_three a b c hT
  unfold StarTest
  rw [hu, hv, hz]
  constructor
  · intro h
    funext i j k
    have hn := (mul_pos (mul_pos (a.pos i) (b.pos j)) (c.pos k)).ne'
    exact mul_left_cancel₀ hn (h i j k)
  · rintro rfl
    intro i j k
    rfl

theorem star_passes (h : stationaryBasis pi phi) (a b c : Arm d) :
    StarTest (productMoment pi phi) (scaleThree a b c (productMoment pi phi)) :=
  (star_iff _ a b c (stationary_pairs h)).2 rfl

namespace Triangle

def left (p : Triangle d) : Arm d := ⟨p.U, p.U0, p.U_pos⟩
def right (p : Triangle d) : Arm d := ⟨p.V, p.V0, p.V_pos⟩
def hybrid (p : Triangle d) : Arm d := ⟨p.Z, p.Z0, p.Z_pos⟩

theorem scale_observed (p : Triangle d) (C : Trinet d) (a b c : Arm d) :
    p.observed C a b c =
      scaleThree (a.comp p.left) (b.comp p.right) (c.comp p.hybrid) (p.norm C) := by
  funext i j k
  simp only [observed, scaleThree, Arm.comp, left, right, hybrid, norm]
  have hu := p.U_pos i
  have hv := p.V_pos j
  have hz := p.Z_pos k
  field_simp

theorem fails (hd : 2 ≤ d) (h : stationaryBasis pi phi) (p : Triangle d) (a b c : Arm d) :
    ¬ StarTest (productMoment pi phi) (p.observed (productMoment pi phi) a b c) := by
  rw [scale_observed, star_iff _ _ _ _ (normalized_pairs h p)]
  exact triangle_not_star hd h p

theorem weights_bounded {u v w : Arm d} (hu : u.strict) (hv : v.strict) (hw : w.strict)
    {t : ℝ} (lo : 0 < t) (hi : t < 1) : (ofChannels u v w hu t lo hi).bounded := by
  exact Arm.at_most_one (Arm.mix_strict hv hw lo hi)

end Triangle

end GTRQuarnets
