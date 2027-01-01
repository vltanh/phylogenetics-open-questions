module

public import CriticalCensus.Score

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem gaussian_balanced {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x : Vec d) : balanced (fun z => density V (z-x)) x := by
  sorry

theorem compare_tests {d : ℕ} {p q : Vec d → ℝ} {x : Vec d} {L : ℝ}
    (hp : balanced p x) (hq : balanced q x) (hi : Integrable (weighted p q x))
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) (hL : 0 ≤ L)
    (ht : quadraticError L f ∨ L = 1) :
    |(∫ z, f z * p z) - ∫ z, f z * q z| ≤ L * ∫ z, weighted p q x z := by
  sorry

theorem remove_noise {d : ℕ} {p : Vec d → ℝ} {x : Vec d} {L : ℝ}
    (hp : balanced p x) (hi : Integrable (fun z => ‖z-x‖^2 * p z))
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) (ht : quadraticError L f) :
    |f x - ∫ z, f z * p z| ≤ L * ∫ z, ‖z-x‖^2 * p z := by
  sorry

end CriticalCensus
