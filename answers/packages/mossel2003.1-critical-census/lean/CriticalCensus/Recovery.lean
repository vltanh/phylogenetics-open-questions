module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem blur_box {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hD : Cells b H M π θ C J) {n : ℕ} (hn : H ≤ n)
    {g : Vec d → ℝ} (hg : box g) (hm : Measurable g) : box (blur J n g) := by
  sorry

theorem recover {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hM : Stochastic M) (hD : Cells b H M π θ C J)
    {n : ℕ} (hn : H ≤ n) {f : Counts (d+1) → ℝ} (hf : box f) :
    ∃ g, box g ∧ Measurable g ∧ ∀ i, law b M n i f = law b M n i (blur J n g) := by
  sorry

end CriticalCensus
