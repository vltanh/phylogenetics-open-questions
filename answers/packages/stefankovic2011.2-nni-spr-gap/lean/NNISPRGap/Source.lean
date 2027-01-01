module

public import NNISPRGap.Observations

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def jump (t : ℝ) : ℝ := 3 * (1 - Real.exp (-4*t/3))/4

structure Component (E : Type) [Fintype E] {X R : Type} (D : Classes X R) where
  f : Report E X
  coeff : E → ℝ
  label : E → R
  range : ∀ e, coeff e ∈ Set.Icc (1:ℝ) 3
  distinct : Function.Injective label
  constant : f 0 = D.o
  single : ∀ z e, flips z = {e} → D.A (label e) (f z)

def intensity {E X R : Type} [Fintype E] {D : Classes X R} (S : Component E D)
    (i : R) : ℝ :=
  if h : ∃ e, S.label e = i then S.coeff h.choose else 0

def edgeLaw {E X R : Type} [Fintype E] {D : Classes X R} (S : Component E D)
    (s : ℝ) (e : E) : ℝ := jump (s*S.coeff e)

def mixture {E X R : Type} [Fintype E] {D : Classes X R} (S U : Component E D)
    (s : ℝ) : Distribution X :=
  fun x => (site S.f (edgeLaw S s) x + site U.f (edgeLaw U s) x)/2

def centered {X R : Type} [Fintype X] {n : ℕ} (D : Classes X R) (q : Scale n)
    (p : Distribution X) : Prop :=
  pmf p ∧ (∀ i, |chance p (D.A i) - q.s*D.w i| ≤ q.s/20000) ∧
    chance p (other D) ≤ q.s/(20000*n)


end NNISPRGap
