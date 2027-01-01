module

public import CriticalCensus.Projection
public import CriticalCensus.Crossing
public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

theorem gaussian_pair {d H n : ℕ} {B W : Channel d} (hd : 0 < d) (hH : 0 < H)
    (hs : W.transpose = W) (ho : observed B W H) (hn : H ≤ n) (x y : Vec d) :
    (∀ f, box f → Measurable f →
      |transition B W n f x - transition B W n f y| ≤ PairProfile B W n x y) ∧
    ∃ f, box f ∧ Measurable f ∧ PairProfile B W n x y ≤
      |transition B W n f x - transition B W n f y| := by
  sorry

end CriticalCensus
