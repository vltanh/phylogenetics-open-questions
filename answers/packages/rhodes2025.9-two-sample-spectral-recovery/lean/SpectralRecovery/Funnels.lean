module

public import SpectralRecovery.Funnel
public import SpectralRecovery.FiniteFiber

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence

namespace Funnel

variable {X : Type*}

theorem total_probability (R : Route) : R.prob true + R.prob false = 1 := by
  induction R with
  | port b => cases b <;> simp [Route.prob]
  | fork p _ l r hl hr =>
      simp only [Route.prob,blend]
      linear_combination p * hl + (1-p) * hr

/-- `thm:collapse` For common inheritance and a shared population semigroup, a dated binary routing tree is observed only through port weights. -/
theorem common_collapse (K : ℝ → X → X) (hk : SemigroupLaw K) (evaluate : X → ℝ)
    (F : Bool → X) (T : Bool → ℝ) (R : Route) (u : ℝ) (hu : 0 ≤ u)
    (ht : R.clock T u) :
    R.common K evaluate F (K u) =
      R.prob true * evaluate (K (T true) (F true)) +
      R.prob false * evaluate (K (T false) (F false)) := by
  induction R generalizing u with
  | port b s =>
      obtain ⟨hs,he⟩ := ht
      have h := congrFun (hk u s hu hs) (F b)
      rw [he] at h
      cases b <;> simpa [Route.common,Route.prob] using congrArg evaluate h
  | fork p s l r hl hr =>
      obtain ⟨hs,hl',hr'⟩ := ht
      rw [Route.common, hk u s hu hs,hl _ (add_nonneg hu hs) hl',hr _ (add_nonneg hu hs) hr']
      simp only [Route.prob,blend]
      ring

theorem independent_eq (R S : Route) (h : R.prob = S.prob) (n : ℕ) (F : List Bool → ℝ) :
    R.independent n F = S.independent n F := by
  have hw : R.iid = S.iid := by
    funext w
    induction w with
    | nil => rfl
    | cons b w ih => rw [Route.iid,Route.iid,h,ih]
  rw [Route.independent, Route.independent, hw]

theorem pulse_prob (γ p : ℝ) : (pulse γ p).prob = (simple γ).prob := by
  funext b
  rw [pulse, Route.prob, blend]
  ring

theorem extended_prob (γ p : ℝ) : (extended γ p).prob = (simple γ).prob := by
  funext b
  simp only [extended, simple, Route.prob, blend]
  ring

/-- `thm:collapse` The instantaneous replacement preserves every downstream test of any number of independently routed surviving copies. -/
theorem pulse_all_samples (γ p : ℝ) (n : ℕ) (F : List Bool → ℝ) :
    (pulse γ p).independent n F = (simple γ).independent n F := by
  exact independent_eq _ _ (pulse_prob γ p) n F

/-- `thm:collapse` Both the instantaneous and the strictly dated replacement preserve every common-route continuation with a shared semigroup. -/
theorem common_examples (K : ℝ → X → X) (hk : SemigroupLaw K) (evaluate : X → ℝ)
    (F : Bool → X) (γ p : ℝ) :
    (pulse γ p).common K evaluate F (K 0) = (simple γ).common K evaluate F (K 0) ∧
    (extended γ p).common K evaluate F (K 0) = (simple γ).common K evaluate F (K 0) := by
  have hs : (simple γ).clock ports 0 := by norm_num [simple,Route.clock,ports]
  have hp : (pulse γ p).clock ports 0 := by norm_num [pulse,simple,Route.clock,ports]
  have he : (extended γ p).clock ports 0 := by norm_num [extended,Route.clock,ports]
  rw [common_collapse K hk evaluate F ports _ _ le_rfl hp,
    common_collapse K hk evaluate F ports _ _ le_rfl he,
    common_collapse K hk evaluate F ports _ _ le_rfl hs, pulse_prob,extended_prob]
  exact ⟨rfl,rfl⟩

end Funnel

end
end SpectralRecovery
