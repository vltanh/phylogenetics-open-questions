module

public import Bicomb.Moments

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
variable {p : Law} {x : Labels}

private theorem discrete (a b : ℕ) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (a * u - (a : ℝ)^2) + (b * v - (b : ℝ)^2) ≤ a * v + u * b - (2 * a) * b := by
  rcases lt_trichotomy a b with h|h|h
  · have h' : (a : ℝ)+1 ≤ b := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) - a by linarith)
      (show 0 ≤ (b : ℝ) - a + u - v by linarith [hu.1,hv.2])]
  · subst b; linarith
  · have h' : (b : ℝ)+1 ≤ a := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) - b by linarith)
      (show 0 ≤ (a : ℝ) - b + v - u by linarith [hu.2,hv.1])]

/-- Covariance with any event is at most the variance of an integer statistic. -/
theorem discrete_covariance (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (z : Hierarchy → ℕ) (f : Hierarchy → ℝ) (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) :
    expect p x (fun h => z h * f h) - expect p x (fun h => (z h : ℝ)) * expect p x f ≤
    expect p x (fun h => (z h : ℝ)^2) - expect p x (fun h => (z h : ℝ))^2 := by
  let a := fun h => (z h : ℝ)
  let b := fun h => a h * f h - a h^2
  have aux (h : Hierarchy) :
      b h + expect p x b ≤ expect p x f * a h +
        expect p x a * f h - (2 * expect p x a) * a h := by
    have e : expect p x (fun t => b h + b t) ≤
        expect p x (fun t => a h * f t + f h * a t - (2 * a h) * a t) :=
      expect_le hp hx fun t _ => discrete _ _ (hf h) (hf t)
    rw [expect_add, expect_const hp hx] at e
    conv_rhs at e => rw [expect_sub, expect_add, expect_mul, expect_mul, expect_mul]
    linarith
  have e : expect p x (fun h => b h + expect p x b) ≤
      expect p x (fun h => expect p x f * a h +
        expect p x a * f h - (2 * expect p x a) * a h) :=
    expect_le hp hx fun h _ => aux h
  rw [expect_add, expect_const hp hx] at e
  conv_rhs at e => rw [expect_sub, expect_add, expect_mul, expect_mul, expect_mul]
  unfold b a at e
  rw [expect_sub] at e
  linarith

theorem restricted_covariance (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (f : Hierarchy → Prop) :
    expect p x (fun h => if f h then (cherries h : ℝ) else 0) -
      meanCherries p x * mass p x f ≤
      expect p x (fun h => (cherries h : ℝ)^2) - meanCherries p x ^ 2 := by
  have e := discrete_covariance hp hx cherries (fun h => if f h then (1:ℝ) else 0)
    (fun h => by split <;> norm_num)
  simpa only [meanCherries, expect, mass, mul_ite, mul_one, mul_zero] using e

end Bicomb
