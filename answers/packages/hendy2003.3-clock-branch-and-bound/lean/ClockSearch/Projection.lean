import ClockSearch.Pruning

noncomputable section
open Finset

namespace ClockSearch

theorem projected_mass_nonnegative {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    0 ≤ projectedMass mass observe x := by
  apply sum_nonneg
  intro ω hω
  split_ifs
  · exact hmass ω
  · exact le_rfl

theorem projected_mass_probability {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (htotal : ∑ ω, mass ω = 1) :
    ∑ x, projectedMass mass observe x = 1 := by
  unfold projectedMass
  rw [sum_comm]
  simpa using htotal

theorem projection_dominates {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y]
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    projectedMass mass observe x ≤
      projectedMass mass (restriction ∘ observe) (restriction x) := by
  apply sum_le_sum
  intro ω hω
  by_cases h : observe ω=x
  · simp [h,Function.comp_def]
  · simp only [h,if_false]
    split_ifs
    · exact hmass ω
    · exact le_rfl

theorem projected_likelihood_bound {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (data : Fin N → X) :
    sampleProduct (projectedMass mass observe) data ≤
      sampleProduct (projectedMass mass (restriction ∘ observe)) (restriction ∘ data) := by
  apply prod_le_prod₀
  · intro j hj
    exact projected_mass_nonnegative mass observe hmass (data j)
  · intro j hj
    exact projection_dominates mass observe restriction hmass (data j)

theorem completion_class_bound {Θ Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Θ → Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (data : Fin N → X) (region : Set Θ) (U : ℝ)
    (hmass : ∀ θ ∈ region, ∀ ω, 0 ≤ mass θ ω)
    (hprefix : ∀ θ ∈ region,
      sampleProduct (projectedMass (mass θ) (restriction ∘ observe)) (restriction ∘ data) ≤ U) :
    ∀ θ ∈ region, sampleProduct (projectedMass (mass θ) observe) data ≤ U := by
  intro θ hθ
  exact (projected_likelihood_bound (mass θ) observe restriction (hmass θ hθ) data).trans
    (hprefix θ hθ)

theorem monotone_class_bound {Θ : Type*} (L : Θ → ℝ) (parent child : Set Θ)
    (U V : ℝ) (hsub : child ⊆ parent)
    (hU : ∀ θ ∈ parent, L θ ≤ U) (hV : ∀ θ ∈ child, L θ ≤ V) :
    (∀ θ ∈ child, L θ ≤ min U V) ∧ min U V ≤ U := by
  exact ⟨fun θ hθ => le_min (hU θ (hsub hθ)) (hV θ hθ),min_le_left _ _⟩

theorem prune_completion_class {Θ : Type*} (L : Θ → ℝ) (region : Set Θ)
    (U incumbent : ℝ) (hU : ∀ θ ∈ region, L θ ≤ U) (hcut : U < incumbent) :
    ∀ θ ∈ region, L θ < incumbent := by
  intro θ hθ
  exact (hU θ hθ).trans_lt hcut

theorem ordered_relative_likelihood {X : Type*} {N : ℕ}
    (p : X → ℝ) (data : Fin N → X) (q : ℝ) :
    sampleProduct (fun x => p x/q) data = sampleProduct p data/q^N := by
  simp [sampleProduct,prod_div_distrib]

theorem refresh_average (S : Type*) [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) : average π (refresh π x f) = average π f := by
  have hfirst : (∑ s, π.prob s*(x*f s)) = x*average π f := by
    unfold average
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    ring
  have hsecond : (∑ s, π.prob s*((1-x)*average π f)) = (1-x)*average π f := by
    rw [← sum_mul,π.total,one_mul]
  change (∑ s, π.prob s*(x*f s+(1-x)*average π f)) = average π f
  simp_rw [mul_add]
  rw [sum_add_distrib,hfirst,hsecond]
  ring

theorem refresh_semigroup {S : Type*} [Fintype S]
    (π : Stationary S) (x y : ℝ) (f : S → ℝ) (s : S) :
    refresh π x (refresh π y f) s = refresh π (x*y) f s := by
  change x*refresh π y f s+(1-x)*average π (refresh π y f) = _
  rw [refresh_average]
  unfold refresh
  ring

end ClockSearch
