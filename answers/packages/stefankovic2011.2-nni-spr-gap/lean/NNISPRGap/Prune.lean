module

public import NNISPRGap.Scale

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def merged (p r : ℝ) : ℝ := p+r-4*p*r/3

def zeroOn {E : Type} (B : Finset E) (z : E → Letter) : E → Letter :=
  fun i => if i ∈ B then 0 else z i

def joinAt {E : Type} (i j : E) (z : E → Letter) : E → Letter :=
  Function.update z i (z i + z j)

def suppress {E : Type} (i j : E) (a : E → ℝ) : E → ℝ :=
  Function.update a i (merged (a i) (a j))

def projection {E X : Type} (f g : Report E X) (s : ℝ) (a b : E → ℝ) (x : X) : Prop :=
  ∃ (B : Finset E) (i j : E), i ∉ B ∧ j ∈ B ∧
    (∀ z, f z = x → g (zeroOn B (joinAt i j z)) = x) ∧
    ∀ e ∉ B, b e = suppress i j a e ∨ b e = max (suppress i j a e) s


end NNISPRGap
