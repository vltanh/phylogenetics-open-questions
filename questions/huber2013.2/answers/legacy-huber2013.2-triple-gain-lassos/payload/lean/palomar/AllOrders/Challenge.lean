import Mathlib

/-! General finite linear-observation lasso core. All coefficients and domain
assumptions are explicit; no tree reconstruction is assumed. -/
namespace TripleGainAllOrders
variable {Row Par : Type*} [Fintype Par]

noncomputable def observe (coeff : Row → Par → ℝ)
    (w : Par → ℝ) (a : Row) : ℝ := by
  classical
  exact ∑ p : Par, coeff a p * w p

def AllPositive (w : Par → ℝ) : Prop :=
  ∀ p, 0 < w p

def Rich (Admissible : (Par → ℝ) → Prop) : Prop :=
  ∀ d : Par → ℝ, ∃ w : Par → ℝ,
    Admissible w ∧ Admissible (fun p => w p + d p)

theorem observe_add (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p + d p) a =
      observe coeff w a + observe coeff d a := by
  sorry

theorem observe_sub (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p - d p) a =
      observe coeff w a - observe coeff d a := by
  sorry

theorem lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row)
    (Admissible : (Par → ℝ) → Prop) (hrich : Rich Admissible) :
    (∀ w z, Admissible w → Admissible z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  sorry

theorem positive_pair :
    Rich (AllPositive (Par := Par)) := by
  sorry

theorem positive_lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row) :
    (∀ w z, AllPositive w → AllPositive z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  sorry

end TripleGainAllOrders
