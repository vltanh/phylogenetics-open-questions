module

public import NNISPRGap.Union
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem split_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) (i : R) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/10000 < |tally (D.A i) d - N*q.s*D.w i|) ≤
    2 * singleTail q N := by
  sorry

theorem other_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/(10000*n) < tally (other D) d) ≤
    singleTail q N := by
  sorry


end NNISPRGap
