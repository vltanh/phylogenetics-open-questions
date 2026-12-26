module
public import CompositeCorrelation.Results
public section
namespace CompositeCorrelationChallenge
open CompositeCorrelation

/-- Theorem 1. -/
theorem diagonal_identity (m a : ℝ) (hm : 0 < m) :
    m * meanVar m a = 1+(m-1)*a := by
  exact CompositeCorrelation.diagonal_identity m a hm

/-- Theorem 1. -/
theorem lift_psd {p : ℕ} (m : Fin p → ℕ) (hm : ∀ i, 0 < m i)
    (S : Fin p → Fin p → ℝ) (rho : Fin p → ℝ) (hr : ∀ i, rho i ≤ 1) :
    (∀ x, 0 ≤ liftQuad m S rho x) ↔ ∀ z, 0 ≤ meanQuad S z := by
  exact CompositeCorrelation.lift_psd m hm S rho hr

/-- Theorem 2. -/
theorem signed_arc (pi mi pj mj upper : ℝ)
    (first : pi-mj ≤ upper) (second : pj-mi ≤ upper) :
    balanced pi mi + balanced pj mj ≤ upper := by
  exact CompositeCorrelation.signed_arc pi mi pj mj upper first second

/-- Theorem 2. -/
theorem signed_converse (xi xj upper : ℝ) :
    xi+xj ≤ upper ↔ xi-(-xj) ≤ upper ∧ xj-(-xi) ≤ upper := by
  exact CompositeCorrelation.signed_converse xi xj upper

/-- Theorem 3. -/
theorem envelope (num denom floor cap : ℝ) (den : 0 < denom) (positive : 0 < floor)
    (small : floor ≤ denom) (cross : num ≤ cap) (hc : 0 ≤ cap)
    (gram : num/denom ≤ 1) : num/denom ≤ min 1 (cap/floor) := by
  exact CompositeCorrelation.envelope num denom floor cap den positive small cross hc gram

/-- Theorem 3. -/
theorem threshold_gain (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d) :
    (r-d)/r-r ≤ 1-2*Real.sqrt d := by
  exact CompositeCorrelation.threshold_gain r d hr hd

/-- Theorem 3. -/
theorem equal_threshold (t : ℝ) (ht : 0 < t) :
    (t-t^2)/t-t = 1-2*t := by
  exact CompositeCorrelation.equal_threshold t ht

/-- Theorem 4. -/
theorem height_lower (parent child fp fc e : ℝ) (order : fp ≤ fc)
    (hp : parent-e ≤ fp) (hc : fc ≤ child+e) : parent-child ≤ 2*e := by
  exact CompositeCorrelation.height_lower parent child fp fc e order hp hc

/-- Theorem 4. -/
theorem height_candidate (peak y e : ℝ) (he : 0 ≤ e) (major : y ≤ peak)
    (spread : peak-y ≤ 2*e) : |(peak-e)-y| ≤ e := by
  exact CompositeCorrelation.height_candidate peak y e he major spread

end CompositeCorrelationChallenge
