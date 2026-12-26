module

public import BurnInCertificates.Defs

open scoped Classical

@[expose] public section

open scoped BigOperators

namespace BurnInCertificates

theorem envelope_mark
    {X : Type*} [Fintype X] (prior likelihood upper : X → ℝ)
    (hp : isLaw prior) (hZ : 0 < moment prior likelihood)
    (hU : ∀ x, 0 ≤ likelihood x ∧ likelihood x ≤ upper x ∧ 0 < upper x)
    (jump : ℝ) (x y : X) (hx : 0 < likelihood x) :
    (likelihood y / upper y) ≤ min 1 ((likelihood y / upper y)/(likelihood x / upper x)) ∧
    markStep prior likelihood upper jump y =
      (jump * moment prior likelihood / moment prior upper) * posterior prior likelihood y := by
  sorry

theorem first_mark_posterior
    {X : Type*} [Fintype X] (target : X → ℝ) (htarget : isLaw target)
    (alive marked : List X → X → ℝ) (allowed : List X → Prop)
    (hazard : List X → ℝ) (hf : ∀ hist y, marked hist y = hazard hist * target y)
    (m : ℕ) (y : X) :
    firstMarkMass alive marked allowed m y =
      (∑ z, firstMarkMass alive marked allowed m z) * target y := by
  sorry

theorem adaptive_budget
    {X : Type*} [Fintype X] (alive : List X → X → ℝ) (risk : List X → ℝ)
    (hnonneg : ∀ hist x, 0 ≤ alive hist x)
    (hrisk : ∀ hist, 0 ≤ risk hist ∧ risk hist < 1)
    (hsurvival : ∀ hist, (∑ x, alive hist x) ≤ 1 - risk hist)
    (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) (m : ℕ) :
    crossingFailureMass alive risk δ m ≤ δ := by
  sorry

theorem deterministic_contraction
    {X : Type*} [Fintype X] (initial target : X → ℝ) (retained : X → X → ℝ)
    (hi : isLaw initial) (ht : isLaw target) (hk : ∀ x, isLaw (retained x))
    (hstationary : push target retained = target)
    (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (n : ℕ) :
    tv (stepList (commonComponent target retained α) initial n) target
      ≤ (1 - α)^n := by
  sorry

theorem region_error
    {X : Type*} [Fintype X] (joint : X → ℝ) (hnonneg : ∀ x, 0 ≤ joint x)
    (A : Finset X) (lower upper : ℝ) (hlower : 0 < lower)
    (hinside : lower ≤ ∑ x, if x ∈ A then joint x else 0)
    (houtside : (∑ x, if x ∈ A then 0 else joint x) ≤ upper) :
    tv (restrictedLaw joint A) (normalize joint) ≤ upper / (lower + upper) := by
  sorry

theorem jc_transition_bounds
    (z v lo hi : ℝ) (hlo : 0 ≤ lo ∧ lo ≤ z) (hhi : z ≤ hi ∧ hi ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (a b : Nucleotide) :
    tv (jc z a) (jc v a) = 3 / 4 * |z - v| ∧
    (pairProbability z a b ≤ if a = b then (1+3*hi)/16 else (1-lo)/16) := by
  sorry

theorem likelihood_coupling
    {Edge : Type*} [Fintype Edge] (x y : Edge → ℝ) (M : ℕ)
    (siteX siteY : Fin M → ℝ)
    (hunit : ∀ j, (0 ≤ siteX j ∧ siteX j ≤ 1) ∧ (0 ≤ siteY j ∧ siteY j ≤ 1))
    (hsite : ∀ j, |siteX j-siteY j| ≤ (3 / 4 : ℝ) * ∑ e, |x e-y e|) :
    |(∏ j, siteX j) - (∏ j, siteY j)| ≤ (3 / 4 : ℝ) * M * ∑ e, |x e-y e| := by
  sorry

theorem hidden_nni
    (q : Fin 15 → Fin 15 → ℝ) (hq : ∀ x, isLaw (q x))
    (hsymmetric : ∀ x y, q x y = q y x)
    (x y : Fin 15) (hne : x ≠ y) (hno : q x y = 0) (hloop : q x x = 0)
    (eps J : ℝ) (heps : 0 < eps ∧ eps < 1) (hJ : 1 < J) (m : ℕ) :
    let small := fun t => if t = x then (1 : ℝ) else eps
    let big := fun t => if t = x then (1 : ℝ) else if t = y then J else eps
    (∀ z, mhStep small q x z = mhStep big q x z) ∧
    tv (pointMass x) (normalize small) = 1 - 1/(1+14*eps) ∧
    (1 - eps)^m - 1/(1+J+13*eps) ≤
      tv (stepList (mhStep big q) (pointMass x) m) (normalize big) := by
  sorry

end BurnInCertificates
