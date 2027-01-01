module

public import CriticalCensus.Drift

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem forest_integral {d q : ℕ} (b h : ℕ) (M : Channel q) (xs : Level q)
    (f : Level q → Vec d → ℝ) (hf : ∀ ys, Integrable (f ys)) :
    Integrable (fun z => forest b M h xs (fun ys => f ys z)) ∧
    (∫ z, forest b M h xs (fun ys => f ys z)) = forest b M h xs (fun ys => ∫ z, f ys z) := by
  sorry

theorem mixture_balanced {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π)
    (hD : Cells b H M π θ C J) (j h : ℕ) (hh : H ≤ h)
    (xs : Level (d+1)) (hlen : xs.length = b^j) :
    balanced (mixture b M J j h xs)
      (((dual b M)^h).transpose.mulVec (centered b π j xs)) := by
  sorry

theorem mixture_test {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hM : Stochastic M) (hD : Cells b H M π θ C J)
    (j h : ℕ) (hh : H ≤ h) (xs : Level (d+1)) {f : Vec d → ℝ} (hf : box f)
    (hm : Measurable f) :
    forest b M h xs (fun ys => blur J (j+h) f (counts ys)) =
      ∫ z, f z * mixture b M J j h xs z := by
  sorry

end CriticalCensus
