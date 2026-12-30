module

public import LinkedConcordance.Duration

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}

/-- `thm:law` Each entry of the joint law is nonnegative. -/
theorem joint_nonneg (r : Root V H n k) (es : List (Epoch V n k)) (h : H)
    (u : V) (y : Pattern n k) : 0 ≤ jointLaw r es u y h := by
  induction es generalizing u y with
  | nil => exact root_nonneg r h (u,y)
  | cons e es ih =>
    exact action_nonneg e.duration e.chain.full_sub
      (fun z => (es.foldr Epoch.run (r.law h)) (e.relabel z.1, z.2))
      (fun z => ih (e.relabel z.1) z.2) (u, y)

/-- `thm:law` The joint law sums to one. -/
theorem joint_mass [Fintype H] (r : Root V H n k) (es : List (Epoch V n k)) (u : V) :
    ∑ h, ∑ y, jointLaw r es u y h = 1 := by
  induction es generalizing u with
  | nil => exact root_mass r u
  | cons e es ih => exact epoch_mass e (fun h => es.foldr Epoch.run (r.law h)) ih u

/-- `thm:law` The recursion computes the full marked coefficients. -/
theorem joint_coefficients (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (a : Mask n k) (h : H) :
    coefficient (jointLaw r es u) a h = if evenMask a then score r es u a h else 0 := by
  have e : transform (es.foldr Epoch.run (r.law h)) a =
      if evenMask a then es.foldr (fun t => t.runMask a) (r.score a h) else 0 := by
    induction es with
    | nil => exact root_transform r h a
    | cons t ts ih =>
      rw [List.foldr_cons, epoch_transform, ih]
      split
      · rfl
      · exact action_zero t.duration (t.chain.spectral_sub a)
  have h' := congrFun e u
  split <;> rename_i he <;> simpa [he, score, coefficient, transform, jointLaw] using h'

/-- `thm:likelihood` Masked root and epoch calculations recover the joint likelihood. -/
theorem joint_likelihood (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (y : Pattern n k) (h : H) :
    inversion (score r es u) y h = jointLaw r es u y h := by
  have h' := marked_fourier_inversion (jointLaw r es u)
    (fun a l ha => by rw [joint_coefficients, ite_eq_right ha]) y h
  refine Eq.trans ?_ h'
  unfold inversion
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [joint_coefficients]; split <;> rfl

/-- `thm:likelihood` The normalized transform gives the exact species and gene posterior. -/
theorem joint_posterior {S : Type*} [Fintype S] [Fintype H]
    (r : S → Root V H n k) (es : S → List (Epoch V n k)) (u : S → V)
    (π : S → ℝ) (y : Pattern n k)
    (positiveEvidence : 0 < ∑ s, ∑ h, π s * jointLaw (r s) (es s) (u s) y h) :
    (posteriorWeight π (fun s => inversion (score (r s) (es s) (u s)) y) =
      posteriorWeight π (fun s => jointLaw (r s) (es s) (u s) y)) ∧
      ∑ s, ∑ h, posteriorWeight π
        (fun t => inversion (score (r t) (es t) (u t)) y) s h = 1 := by
  have e : (fun s => inversion (score (r s) (es s) (u s)) y) =
      (fun s => jointLaw (r s) (es s) (u s) y) :=
    funext fun s => funext fun h => joint_likelihood _ _ _ _ h
  rw [e]
  exact ⟨rfl, posterior_mass _ _ positiveEvidence⟩

end LinkedConcordance
