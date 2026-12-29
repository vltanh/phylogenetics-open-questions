module
public import DependentQuartets.Bounds
public noncomputable section

namespace DependentQuartetsChallenge
open DependentQuartets
open scoped BigOperators

theorem ordinary_cap (p : ℝ) : p*(1-p) ≤ 1/4 :=
  DependentQuartets.ordinary_cap p

theorem four_blocks (u : ℝ) (hu : 0 ≤ u) (hc : u ≤ 1/4) :
    4*u^2 ≤ u ∧ 3*(4*u^2) ≤ 2*u*(2-u) :=
  DependentQuartets.four_blocks u hu hc

theorem site_bounds (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (edge : Fin 5 → ℝ)
    (he : ∀ i, edge i ∈ Set.Icc (0:ℝ) 1) :
    eventMass (quartet p edge) wrong ≤ p*(1-p) ∧
    3*eventMass (quartet p edge) wrong ≤ eventMass (quartet p edge) varies :=
  DependentQuartets.site_bounds p hp edge he

theorem witness_masses (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) :
    eventMass (witnessLaw mode q) wrong=q ∧
    eventMass (witnessLaw mode q) (fun x => decide (evidence x = .truth ∨ evidence x = .wrongB))=0 ∧
    (∑ x : Pattern, witnessLaw mode q x)=1 :=
  DependentQuartets.witness_masses mode q hq hc

theorem event_domination (t a b k : ℕ) (h : t+k ≤ max a b) : k ≤ a+b :=
  DependentQuartets.event_domination t a b k h

theorem interpolate_mean (a c μ : ℝ) (ha : a ≤ μ) (hc : μ ≤ c) (h : a < c) :
    let θ := (μ-a)/(c-a)
    θ ∈ Set.Icc (0:ℝ) 1 ∧ (1-θ)*a+θ*c=μ :=
  DependentQuartets.interpolate_mean a c μ ha hc h

theorem sharp_module_test (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, admissible X → rejection k X 0 0 0 ≤ bellman k bs 0) ∧
    ∃ X : Experiment bs, fixedMarginal mode X ∧ admissible X ∧ rejection k X 0 0 0 = bellman k bs 0 :=
  DependentQuartets.sharp_module_test mode bs k hk caps

theorem classical_calibration (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, dominated X → rejection k X 0 0 0 ≤ independentTail k bs 0) ∧
    ∃ X : Experiment bs, dominated X ∧ fixedMarginal mode X ∧
      rejection k X 0 0 0 = independentTail k bs 0 :=
  DependentQuartets.classical_calibration mode bs k hk caps

theorem neighboring_dependence (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    neighborJoint q=q^2+q^2*(1-q)^2/2 ∧ q^2<neighborJoint q :=
  DependentQuartets.neighboring_dependence q hq h1

theorem one_module (B : Block) (k : ℕ) (hk : 1≤k) (hb : k≤B.b) :
    bellman k [B] 0 = min 1 (B.b*B.q/k) :=
  DependentQuartets.one_module B k hk hb

end DependentQuartetsChallenge
