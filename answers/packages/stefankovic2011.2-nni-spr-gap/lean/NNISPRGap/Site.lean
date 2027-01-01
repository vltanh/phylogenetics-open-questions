module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

abbrev Letter := Fin 2 × Fin 2

def change (a : ℝ) (c : Letter) : ℝ := if c = 0 then 1-a else a/3

def legal {E : Type} (a : E → ℝ) : Prop := ∀ e, a e ∈ Set.Icc 0 (3/4 : ℝ)

abbrev Report (E X : Type) := (E → Letter) → X

def word {E I : Type} [Fintype E] (s : E → I → Bool) : Report E (I → Letter) :=
  fun z i => ∑ e, if s e i then z e else 0

def reads {E X : Type} (f : Report E X) : Prop :=
  ∀ (z : E → Letter) (i : E), Function.Injective fun t => f (Function.update z i t)

def massAt {E : Type} [Fintype E] (a : E → ℝ) (z : E → Letter) : ℝ :=
  ∏ e, change (a e) (z e)

def site {E X : Type} [Fintype E] (f : Report E X) (a : E → ℝ) (x : X) : ℝ :=
  ∑ z, if f z = x then massAt a z else 0

def flips {E : Type} [Fintype E] (z : E → Letter) : Finset E :=
  Finset.univ.filter fun e => z e ≠ 0

def total {E : Type} [Fintype E] (a : E → ℝ) : ℝ := ∑ e, a e


end NNISPRGap
