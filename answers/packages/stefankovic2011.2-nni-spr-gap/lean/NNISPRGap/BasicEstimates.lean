module

public import NNISPRGap.Scale
public import NNISPRGap.Factors

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem scale_bounds {n : ℕ} (q : Scale n) :
    (1:ℝ) ≤ n ∧ 0 < q.L ∧ 0 < q.T ∧ q.T ≤ q.H ∧ q.s ≤ 1/4 ∧
    Real.exp (-1) ≤ 1-q.H := by
  sorry

theorem exp_loss {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    Real.exp (-2*x) ≤ 1-x := by
  sorry

theorem universal_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f : Report E X} (hf : reachable n f) (x : X) {a : E → ℝ} (ha : legal a)
    (hl : ∀ e, q.δ ≤ a e) (hu : total a ≤ q.H) :
    Real.exp (-3*(n:ℝ)*q.L) ≤ site f a x := by
  sorry

theorem trial_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) (f : Report E X) :
    Real.exp (-4*(n:ℝ)*q.s) ≤ site f (fun _ => q.s) (f 0) := by
  sorry


end NNISPRGap
