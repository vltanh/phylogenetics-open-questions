import SameSite.Main

open scoped Classical

noncomputable section

open scoped BigOperators
open SameSite

namespace SameSiteTarget

theorem second_moment {E : Type*} [Fintype E] (k : ℕ) (p q : E → ℝ)
    (hp : IsProbability p) (hq : FullSupport q) :
    (∑ x : Indicators k E, (mass p x)^2 / mass q x) =
      Real.exp ((k : ℝ) * logMoment p q) := by
  exact SameSite.second_moment k p q hp hq

theorem same_site_transfer {E : Type*} [Fintype E] {k : ℕ} (p q : E → ℝ)
    (hp : IsProbability p) (hq : FullSupport q) (a : Indicators k E → ℝ) (ha : IsRisk a) :
    (risk p a)^2 ≤ risk q a * Real.exp ((k : ℝ) * logMoment p q) := by
  exact SameSite.same_site_transfer p q hp hq a ha

theorem grid_error {E : Type*} [Fintype E] {k n : ℕ} (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C)
    (p q : E → ℝ) (hp : IsProbability p) (hq : FullSupport q) (a : Indicators k E → ℝ)
    (ha : IsRisk a) (baseline : risk q a ≤ (n : ℝ) * Real.exp (-(k : ℝ) / C)) :
    risk p a ≤ min 1 (Real.sqrt (n : ℝ) *
      Real.exp (-(k : ℝ) / 2 * (C⁻¹ - logMoment p q))) := by
  exact SameSite.grid_error hn C hC p q hp hq a ha baseline

theorem logarithmic_sites {E : Type*} [Fintype E] {k n : ℕ} (hn : 4 ≤ n)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hδone : δ < 1) (p q : E → ℝ)
    (hp : IsProbability p) (hq : FullSupport q) (a : Indicators k E → ℝ) (ha : IsRisk a)
    (baseline : risk q a ≤ (n : ℝ) * Real.exp (-(k : ℝ) / C))
    (moment : logMoment p q ≤ (2 * C)⁻¹)
    (sites : 2 * C * Real.log (n : ℝ) + 4 * C * Real.log (1 / δ) ≤ (k : ℝ)) :
    risk p a ≤ δ := by
  exact SameSite.logarithmic_sites hn C δ hC hδ hδone p q hp hq a ha baseline moment sites

theorem radius_controls_moment {E : Type*} [Fintype E] (r : ℕ) (hr : r = 2 ∨ r = 4)
    (C f g : ℝ) (hC : 0 < C) (hf : 0 < f) (hfg : f ≤ g) (d h : E → ℝ)
    (hd : rangeBound f g d) (hh : rangeBound f g h)
    (near : (∑ e : E, (d e - h e)^2) ≤ radiusSq r C f g) :
    logMoment (changeRate r ∘ d) (changeRate r ∘ h) ≤ (2 * C)⁻¹ := by
  exact SameSite.radius_controls_moment r hr C f g hC hf hfg d h hd hh near

theorem selected_cherry {k m : ℕ} (θ : ℝ) (hθ : 1 / Real.sqrt 2 < θ) (hθone : θ < 1) :
    risk (k := k) (E := Fin m) (fun _ => (1 + θ^2) / 2) selectedPerfect =
      1 - (1 - ((1 + θ^2) / 2)^k)^m := by
  exact SameSite.selected_cherry θ hθ hθone

end SameSiteTarget
