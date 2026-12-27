module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public noncomputable section
namespace StarMixture

def probability {A : Type} [Fintype A] (p : A → ℝ) :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def supported {A : Type} (p q : A → ℝ) := ∀ a, 0 < p a → 0 < q a

def relative {A : Type} [Fintype A] (p q : A → ℝ) :=
  ∑ a, p a * Real.log (p a / q a)

def full {A : Type} [Fintype A] (p q : A → ℝ) := ∑ a, |p a - q a|

def phi (t : ℝ) := 2*t*Real.log t - 5*t + 14 - 27/(t+2)

def slope (t : ℝ) := 2*Real.log t - 3 + 27/(t+2)^2

structure Mixture (I H A : Type) [Fintype H] [Fintype A] where
  w : H → ℝ
  r : H → I → A → ℝ
  root : probability w
  rows : ∀ h i, probability (r h i)

def law {I H A : Type} [Fintype I] [Fintype H] [Fintype A]
    (p : Mixture I H A) (s : I → A) :=
  ∑ h, p.w h * ∏ i, p.r h i (s i)

def extendRow {A H : Type} [DecidableEq H] [Fintype A]
    (e : A ↪ H) (r : A → ℝ) (h : H) :=
  ∑ a, if e a = h then r a else 0

def emit {I H A : Type} [DecidableEq H] [Fintype I] [Fintype H] [Fintype A]
    (e : A ↪ H) (p : Mixture I H A) (s : I → H) :=
  ∑ h, p.w h * ∏ i, extendRow e (p.r h i) (s i)

end StarMixture
