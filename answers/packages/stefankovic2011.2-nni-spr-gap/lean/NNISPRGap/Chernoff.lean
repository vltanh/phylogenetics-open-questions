module

public import NNISPRGap.Sampling

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem iid_pmf {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p) (N : ℕ) :
    pmf (iid p N) := by
  sorry

theorem chernoff {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p) (N : ℕ)
    (A : X → Prop) {t : ℝ} (ht : |t| ≤ 1) (b : ℝ) :
    chance (iid p N) (fun d => (N:ℝ)*b ≤ t*tally A d) ≤
      Real.exp ((N:ℝ)*(chance p A * (t+t^2)-b)) := by
  sorry


end NNISPRGap
