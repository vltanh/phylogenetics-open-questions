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

namespace StarMixtureChallenge
open StarMixture Finset

theorem phi_nonneg (t : ℝ) (h : 0 < t) : 0 ≤ phi t := by
  sorry

theorem scalar (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    3*(p-q)^2 ≤ 2*(p+2*q)*(p*Real.log (p/q) - p + q) := by
  sorry

theorem dual (p q t : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    (6*t) * |p-q| ≤ 6 * (p*Real.log (p/q) - p + q) + t^2*(p+2*q) := by
  sorry

theorem pinsker {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) : full p q ^ 2 ≤ 2 * relative p q := by
  sorry

theorem transfer {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) (ε : ℝ) (e : 0 ≤ ε)
    (v : relative p q ≤ ε^2/2) : full p q ≤ ε := by
  sorry

theorem law_prob {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I]
    (p : Mixture I H A) : probability (law p) := by
  sorry

theorem row_on {H A : Type} [Fintype A] [DecidableEq H]
    (e : A ↪ H) (r : A → ℝ) (a : A) :
    extendRow e r (e a) = r a := by
  sorry

theorem row_prob {H A : Type} [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (r : A → ℝ) (h : probability r) :
    probability (extendRow e r) := by
  sorry

theorem star_on {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) (s : I → A) :
    emit e p (e ∘ s) = law p s := by
  sorry

theorem star_off {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) (t : I → H)
    (h : t ∉ Set.range (fun s : I → A => e ∘ s)) : emit e p t = 0 := by
  sorry

theorem star_prob {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) : probability (emit e p) := by
  sorry

theorem star_error {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p q : Mixture I H A) :
    full (emit e p) (emit e q) = full (law p) (law q) := by
  sorry

theorem star_transfer {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p q : Mixture I H A) (ε : ℝ) (h : 0 ≤ ε)
    (s : supported (law p) (law q)) (k : relative (law p) (law q) ≤ ε^2/2) :
    probability (emit e q) ∧ full (emit e p) (emit e q) ≤ ε := by
  sorry

theorem best (c : ℝ) (l : 0 ≤ c) (u : c < 2) :
    ∃ p q : Bool → ℝ, probability p ∧ probability q ∧ supported p q ∧
      c * relative p q < full p q ^ 2 := by
  sorry

end StarMixtureChallenge
