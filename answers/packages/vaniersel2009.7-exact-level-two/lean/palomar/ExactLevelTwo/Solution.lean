module
public import ExactLevelTwo.Results
public import ExactLevelTwo.Certificate
public noncomputable section

namespace ExactLevelTwoChallenge
open Set Finset ExactLevelTwo
open scoped Classical BigOperators

theorem critical_parameter : ∃! p : ℝ, 1/2 < p ∧ p < 2/3 ∧ P p = 0 :=
  ExactLevelTwo.critical_parameter

theorem root_isolation : ∃! z : ℝ, isolated z :=
  ExactLevelTwo.root_isolation

theorem sharp_root_bracket (z : ℝ) (hz : isolated z) :
    610426439486258/10^15 < z ∧ z < 610426439486260/10^15 :=
  ExactLevelTwo.sharp_root_bracket z hz

theorem rational_core_witness : (8312/10000 : ℝ) < core (387/1000) (67/1000) (260/1000) (286/1000) :=
  ExactLevelTwo.rational_core_witness

theorem core_side_optimization (p r d : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : r ∈ Icc 0 (1-p)) (hd : 0 ≤ d) (hd₁ : d < 1) :
    let rMax := min (1-p) ((2-p)/4)
    0 ≤ rMax ∧ rMax ≤ 1-p ∧
    core ((1-d)*p) ((1-d)*(1-p-r)) ((1-d)*r) d ≤
      core ((1-d)*p) ((1-d)*(1-p-rMax)) ((1-d)*rMax) d :=
  ExactLevelTwo.core_side_optimization p r d hp hp₁ hr hd hd₁

theorem side_convex_bound {ι : Type} (children : Finset ι)
    (size : ι → ℝ) (hsize : ∀ i ∈ children, 0 ≤ size i)
    (beta L : ℝ) (hbeta : 0 ≤ beta) :
    let total := ∑ i ∈ children, size i
    (∑ i ∈ children, (beta*(size i)^3 - L*(size i)^2/2)) ≤
      max 0 (beta*total^3 - L*total^2/2) :=
  ExactLevelTwo.side_convex_bound children size hsize beta L hbeta

theorem bernstein_cubic_nonpositive {ι : Type} (vertices : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ vertices, 0 ≤ x i) (polar : ι → ι → ι → ℝ)
    (certificate : ∀ i ∈ vertices, ∀ j ∈ vertices, ∀ k ∈ vertices, polar i j k ≤ 0) :
    (∑ i ∈ vertices, ∑ j ∈ vertices, ∑ k ∈ vertices, polar i j k * x i * x j * x k) ≤ 0 :=
  ExactLevelTwo.bernstein_cubic_nonpositive vertices x hx polar certificate

theorem ratio_bound_of_certificate (bound : ℝ) (hbound : 0 ≤ bound)
    (certificate : ∀ g I w, admissible g I w → sixA g I w ≤ bound*denom I w) :
    ∀ v ∈ ratios, v ≤ bound :=
  ExactLevelTwo.ratio_bound_of_certificate bound hbound certificate

theorem exact_constant_of_ratio_certificate (z : ℝ) (hz : isolated z)
    (reduction : IsGreatest ratios (3*tau 2-1))
    (upper : ∀ v ∈ ratios, v ≤ 3*z-1)
    (attainment : 3*z-1 ∈ ratios) : isolated (tau 2) :=
  ExactLevelTwo.exact_constant_of_ratio_certificate z hz reduction upper attainment

theorem finite_guarantee_of_positive (positive : 0 < tau 2)
    (n : ℕ) (hn : 3 ≤ n) (T : Finset Triple) (subset : T ⊆ profile n) (nonempty : T.Nonempty) :
    ∃ N : Network, Valid N n 2 ∧ tau 2 * (T.card : ℝ) ≤ score N T :=
  ExactLevelTwo.finite_guarantee_of_positive positive n hn T subset nonempty

end ExactLevelTwoChallenge
