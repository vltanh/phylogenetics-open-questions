module

public import NNISPRGap.Site

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def likelihood {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X)
    (a : E → ℝ) : ℝ := ∏ j, site f a (d j)

def peak {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X) : ℝ :=
  sSup (likelihood f d '' {a | legal a})

def box {E : Type} (a : E → ℝ) (r : ℝ) : Set (E → ℝ) :=
  Set.Icc (fun e => r * a e) (fun e => r * a e + (1-r) * (3/4))

def floorAt {E : Type} (a : E → ℝ) (δ : ℝ) : E → ℝ := fun e => max (a e) δ

def integrated {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X)
    (μ : Measure (E → ℝ)) : ℝ := ∫ a, likelihood f d a ∂μ


end NNISPRGap
