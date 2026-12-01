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
  classical
  change (∑ p : Par, coeff a p * (w p + d p)) =
    (∑ p : Par, coeff a p * w p) +
      (∑ p : Par, coeff a p * d p)
  simp only [mul_add, Finset.sum_add_distrib]

theorem observe_sub (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p - d p) a =
      observe coeff w a - observe coeff d a := by
  classical
  change (∑ p : Par, coeff a p * (w p - d p)) =
    (∑ p : Par, coeff a p * w p) -
      (∑ p : Par, coeff a p * d p)
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row)
    (Admissible : (Par → ℝ) → Prop) (hrich : Rich Admissible) :
    (∀ w z, Admissible w → Admissible z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  constructor
  · intro h d hd
    obtain ⟨w, hw, hz⟩ := hrich d
    have heq : ∀ a ∈ observed,
        observe coeff w a = observe coeff (fun p => w p + d p) a := by
      intro a ha
      rw [observe_add, hd a ha, add_zero]
    have hsame := h w (fun p => w p + d p) hw hz heq
    funext p
    have hp := congrFun hsame p
    change w p = w p + d p at hp
    linarith
  · intro h w z hw hz heq
    have hnull : ∀ a ∈ observed,
        observe coeff (fun p => z p - w p) a = 0 := by
      intro a ha
      rw [observe_sub]
      exact sub_eq_zero.mpr (heq a ha).symm
    have hh := h (fun p => z p - w p) hnull
    funext p
    have hp := congrFun hh p
    change z p - w p = 0 at hp
    linarith

theorem positive_pair :
    Rich (AllPositive (Par := Par)) := by
  intro d
  refine ⟨(fun p => |d p| + 1), ?_, ?_⟩
  · intro p
    positivity
  · intro p
    have hbound : -|d p| ≤ d p := neg_abs_le (d p)
    dsimp [AllPositive]
    linarith

theorem positive_lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row) :
    (∀ w z, AllPositive w → AllPositive z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  exact lasso_iff_nullspace coeff observed AllPositive positive_pair

end TripleGainAllOrders
