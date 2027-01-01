module

public import NNISPRGap.Edits
public import NNISPRGap.Stable
public import NNISPRGap.Scored
public import NNISPRGap.Regraft

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem charge_site {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g)
    {C : Plan D} {a b : E → ℝ} (ha : shortFit q a) (hb : realizes C q f g a b) (x : X) :
    Real.exp (charge C q x) * site f a x ≤ site g b x := by
  sorry


end NNISPRGap
