module

public import FixedTierMixing.Small
public import FixedTierMixing.Sampler

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:network` -/
theorem network_bound {V I : Type*} [Fintype V] [DecidableEq V]
    (n r : ℕ) (hn : 2 ≤ n) {A : Fin (n+2*r) → Type*} [∀ i, Fintype (A i)]
    (a : Actions V I) (μ : V → ℝ) (p lo ratio : ℝ)
    (hp : 0 < p) (hl : 0 < lo) (hg : 0 < ratio)
    (sample : Samples a (choices n r) (p / (maxArcs n r : ℝ)^2) (p/3))
    (law : boundedLaw μ lo (ratio*lo)) (J : Codes A → V)
    (display : Display3 (neighbors a) (2^r) J)
    (plan : Staging (neighbors a) n r (4*r+2) univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := networkFactor n r ratio p
    Reversible P μ ∧ Comparison P μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 3*R/p * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε := by
  intro P R
  have m : 0 < maxArcs n r := by unfold maxArcs; omega
  have hm : 0 < (maxArcs n r : ℝ) := by exact_mod_cast m
  have eq : 1 + layerFactor (choices n r) (incidenceCap r) (4*r+2)
      (n+2*r) (2^r) (ratio*lo) (lo*(p/(maxArcs n r : ℝ)^2)) = R := by
    unfold R layerFactor networkFactor
    push_cast
    field_simp
  have th := sampler_mixing n r (4*r+2) (choices n r) a μ
    (p / (maxArcs n r : ℝ)^2) (p/3) lo (ratio*lo) (by positivity) (by positivity)
    hl (by positivity) sample law J _ display plan
  dsimp only at th
  rw [eq,show R / (p/3) = 3*R/p by ring] at th
  exact th

end FixedTierMixing.Proof
