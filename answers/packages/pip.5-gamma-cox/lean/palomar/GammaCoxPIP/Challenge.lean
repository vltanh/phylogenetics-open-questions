module

public import GammaCoxPIP.Core

set_option autoImplicit false

public section

namespace GammaCoxPIP

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

variable {m : ℕ} {A : Type*} [Fintype A] {T : Tree m}

theorem gamma_tilt_density (a b u x : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    gammaPDFReal a b x * exp (-(u * x)) =
      (b / (b + u)) ^ a * gammaPDFReal a (b + u) x := by
  sorry

theorem gamma_rising (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Gamma (a + (k : ℝ)) = Gamma a * rising a k := by
  sorry

theorem gamma_moment_density (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (k : ℕ) :
    (x ^ k) * gammaPDFReal a b x =
      (rising a k / b ^ k) * gammaPDFReal (a + (k : ℝ)) b x := by
  sorry

theorem gamma_tilt_integral {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (g : ℝ → ℝ) :
    (∫ x, exp (-(u * x)) * g x ∂gammaMeasure a b) =
      (b / (b + u)) ^ a * ∫ x, g x ∂gammaMeasure a (b + u) := by
  sorry

theorem gamma_power_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ x, x ^ k ∂gammaMeasure a b) = rising a k / b ^ k := by
  sorry

theorem visible_nonneg (M : Model T A) (v : Fin m) : 0 ≤ visible M v := by
  sorry

theorem transform_coefficient (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (j : ℕ) :
    (transform M P v H).coeff j = ∑ k ∈ H.support,
      if j ≤ k then H.coeff k * (k.choose j : ℝ) * transfer M v ^ j *
        shiftedMoment M P v (k - j) else 0 := by
  sorry

theorem transform_degree (M : Model T A) (P : Prior m) (v : Fin m) (H : Polynomial ℝ) :
    (transform M P v H).natDegree ≤ H.natDegree := by
  sorry

theorem transform_nonnegative (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (hH : ∀ i, 0 ≤ H.coeff i) (j : ℕ) :
    0 ≤ (transform M P v H).coeff j := by
  sorry

theorem message_coefficients_nonnegative (M : Model T A) (P : Prior m)
    (n : Fin m → ℕ) (fuel : ℕ) (v : Fin m) (j : ℕ) :
    0 ≤ (messageFuel M P n fuel v).coeff j := by
  sorry

theorem endpoint_sum_exact (block : ℕ → ℕ → ℕ → ℝ) (k n : ℕ) :
    blockStep block k n = endpointSum block k n := by
  sorry

theorem concatenate_blocks [DecidableEq A] (M : ℕ → Model T A) (P : ℕ → Prior m)
    (cs : List (Column m A)) (k : ℕ) :
    let score := fun j h i => marginal (M j) (P j) ((cs.take i).drop h)
    blockStep score k cs.length = endpointSum score k cs.length := by
  sorry

theorem gamma_power_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Integrable (fun x => x ^ k) (gammaMeasure a b) := by
  sorry

theorem transform_expectation (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (x : ℝ) :
    (transform M P v H).eval x =
      ∫ r, H.eval (arrival M v * r + transfer M v * x)
        ∂gammaMeasure (P.shape v) (P.rate v + visible M v) := by
  sorry

end GammaCoxPIP
