module

public import NNISPRGap.Convolution

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem collapse_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {B : Finset E} {i j : E} (hi : i ∉ B) (hj : j ∈ B) (g : Report E X) (x : X) :
    site (fun z => g (zeroOn B (joinAt i j z))) a x =
      site (g ∘ zeroOn B) (suppress i j a) x := by
  sorry


end NNISPRGap
