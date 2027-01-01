module

public import CriticalCensus.Moments

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def statistic {q : ℕ} (b n : ℕ) (u : Vec q) (c : Counts q) : ℝ :=
  (∑ a, u a * (c a:ℝ)) / (b:ℝ)^n

def second {q : ℕ} (b : ℕ) (M : Channel q) (u : Vec q) (n : ℕ) (i : Fin q) : ℝ :=
  law b M n i (fun c => (statistic b n u c)^2)

theorem statistic_moments {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (u : Vec q) (n : ℕ) (i : Fin q) :
    law b M n i (statistic b n u) = (M^n).mulVec u i ∧
    (b:ℝ) * second b M u (n+1) i = (∑ j, M i j * second b M u n j) +
      ((b:ℝ)-1) * ((M^(n+1)).mulVec u i)^2 := by
  sorry

end CriticalCensus
