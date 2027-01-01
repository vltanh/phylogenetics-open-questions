module

public import CriticalCensus.RecoverCells
public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem test_blend {d b h j : ℕ} {F : Family d} {xs : Level (d+1)}
    {P : Block d} (hP : describes P F h xs) (hb : 2 ≤ b) (L : Frame d) (π : Vec (d+1))
    {f : Vec d → ℝ} (hf : Continuous f) :
    let p := blend F (spread L b π) j h xs
    Integrable (fun z => f z * p z) ∧
    (∫ z, f z * p z) = P.avg (fun y =>
      ∫ z, f z * tile L (scale b (j+h)) (centered b π (j+h) y) z) := by
  let g := fun y z => f z * tile L (scale b (j+h)) (centered b π (j+h) y) z
  have hi (y : Level (d+1)) : Integrable (fun z => P.weight y * g y z) :=
    (tile_integrable L (scale_pos hb (j+h)) (centered b π (j+h) y) hf).const_mul _
  have hsum : (fun z => f z * blend F (spread L b π) j h xs z) =
      fun z => ∑ y ∈ P.support, P.weight y * g y z := by
    funext z
    rw [blend, hP, FinLaw.avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  dsimp only
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun y _ => hi y, ?_⟩
  rw [integral_finsetSum _ fun y _ => hi y]
  simp only [g, integral_const_mul, FinLaw.avg]

theorem blend_probability {d b h j : ℕ} {F : Family d} {xs : Level (d+1)}
    {P : Block d} (hP : describes P F h xs) (hb : 2 ≤ b) (L : Frame d) (π : Vec (d+1)) :
    let p := blend F (spread L b π) j h xs
    (∀ z, 0 ≤ p z) ∧ Integrable p ∧ (∫ z, p z) = 1 := by
  have hs := scale_pos hb (j+h)
  constructor
  · intro z
    rw [blend, hP]
    refine (P.avg_const 0).symm.le.trans (P.avg_mono ?_)
    intro y _
    exact (tile_balanced L hs (centered b π (j+h) y)).1.1 z
  · have hm (x : Vec d) : (∫ z, tile L (scale b (j+h)) x z) = 1 :=
      (tile_balanced L hs x).1.2.2.1
    simpa only [one_mul, hm, P.avg_const] using
      test_blend (j := j) hP hb L π (f := fun _ => 1) continuous_const

end CriticalCensus
