module
public import PDCoverage.Transitions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem crossing {A C E : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (q : ℚ) (depth : ℕ → ℚ)
    (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    let T := threshold c q
    let f := fun X : Finset A => if T X then depth X.card else 0
    let z := law P T f
    let μ := raw P T f es l need / z
    0 < z → law P T (fun X => f X * pd es l need X) / z = μ ∧
      law P T (fun X => f X * (pd es l need X - μ)^2) / z =
        squareRaw P T f es l need / z - μ^2 := by
  intro T f z μ h
  exact ⟨congrArg (fun t => t / z) (firstStop P T f es l need),varianceStop P T f es l need h⟩

end PDCoverage
