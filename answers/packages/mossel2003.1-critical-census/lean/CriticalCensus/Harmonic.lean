module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem fixed_constant {q : ℕ} {M : Channel q} {π : Vec q}
    (hM : Stochastic M) (hp : IrreducibleChannel M) (hπ : Stationary M π)
    {x : Fin q → ℂ} (hx : (M.map Complex.ofReal).mulVec x = x) :
    x = fun _ => dotProduct (fun i => (π i : ℂ)) x := by
  sorry

end CriticalCensus
