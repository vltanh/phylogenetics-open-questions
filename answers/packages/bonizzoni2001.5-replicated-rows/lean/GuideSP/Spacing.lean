module
public import GuideSP.Merge
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

theorem pin (j k h fee : ℕ) (small : fee < h)
    (left : j*(h+1) ≤ k*(h+1) + fee) (right : k*(h+1) ≤ j*(h+1) + fee) :
    j = k := by
  rcases lt_trichotomy j k with l|e|r
  · nlinarith [Nat.mul_le_mul_right (h+1) (show j+1 ≤ k by omega)]
  · exact e
  nlinarith [Nat.mul_le_mul_right (h+1) (show k+1 ≤ j by omega)]

theorem separated (d h c m : ℝ) (far : 3*d ≤ h) (via : m ≤ d+c)
    (mpos : 0 ≤ m)
    (counts : c < h → ∃ f u : ℝ, 0 ≤ u ∧ d+f+u ≤ c ∧ m ≤ 2*f+u) :
    d ≤ c ∧ m ≤ 2*(c-d) := by
  by_cases e : c < h
  · obtain ⟨f,u,a,b,g⟩ := counts e
    constructor <;> linarith
  constructor <;> linarith

end GuideSP
