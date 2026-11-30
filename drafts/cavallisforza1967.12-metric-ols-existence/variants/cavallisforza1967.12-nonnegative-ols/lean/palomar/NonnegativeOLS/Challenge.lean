import Mathlib
open scoped BigOperators
namespace NonnegativeOLS.Challenge

def energy {P : Type*} [Fintype P] (w r : P → ℝ) : ℝ :=
  ∑ p, w p * (r p)^2

def pairing {P : Type*} [Fintype P] (w r z : P → ℝ) : ℝ :=
  ∑ p, w p * r p * z p

theorem energy_nonneg {P : Type*} [Fintype P] (w r : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) : 0 ≤ energy w r := by
  sorry

theorem energy_step {P : Type*} [Fintype P] (w r z : P → ℝ) (t : ℝ) :
    energy w (fun p => r p + t * z p) =
      energy w r + 2*t*pairing w r z + t^2*energy w z := by
  sorry

theorem local_slope (g c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → 0 ≤ 2*t*g + t^2*c) :
    0 ≤ g := by
  sorry

theorem local_normal (g c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      0 ≤ 2*t*g + t^2*c ∧ 0 ≤ 2*t*(-g) + t^2*c) : g = 0 := by
  sorry

theorem block_residuals_zero {I : Type*} [Fintype I]
    (R : I → I → ℝ) (hd : ∀ i, R i i = 0)
    (hr : ∀ i, ∑ j, R i j = 0)
    (hp : ∀ i j, i ≠ j →
      0 ≤ (∑ k, R i k) + (∑ k, R j k) - 2*R i j) :
    ∀ i j, R i j = 0 := by
  sorry

theorem union_gradient_zero {I : Type*} [Fintype I]
    (R : I → I → ℝ) (h : ∀ i j, R i j = 0) (A B : Finset I) :
    (∑ i ∈ A, ∑ j ∈ B, R i j) = 0 := by
  sorry

theorem three_blocks (x y z : ℝ)
    (hxy : x+y=0) (hxz : x+z=0) (hyz : y+z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  sorry

theorem pairing_linear_combination {P E : Type*} [Fintype P] [Fintype E]
    (w r : P → ℝ) (v : E → P → ℝ) (a : E → ℝ)
    (h : ∀ e, pairing w r (v e) = 0) :
    pairing w r (fun p => ∑ e, a e * v e p) = 0 := by
  sorry

theorem stationary_minimum {P : Type*} [Fintype P] (w r z : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) (h : pairing w r z = 0) :
    energy w r ≤ energy w (fun p => r p + z p) := by
  sorry

theorem stationary_span_minimum {P E : Type*} [Fintype P] [Fintype E]
    (w r : P → ℝ) (v : E → P → ℝ) (a : E → ℝ)
    (hw : ∀ p, 0 ≤ w p) (h : ∀ e, pairing w r (v e) = 0) :
    energy w r ≤ energy w (fun p => r p + ∑ e, a e * v e p) := by
  sorry

theorem product_residual_zero {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (ra : A → ℝ) (rb : B → ℝ)
    (rab : A → B → ℝ)
    (ha : (∑ a, u a * ra a) = 0)
    (hb : (∑ b, v b * rb b) = 0)
    (hab : (∑ a, ∑ b, u a * v b * rab a b) = 0) :
    (∑ a, ∑ b, u a * v b * (ra a + rb b - rab a b)) = 0 := by
  sorry

theorem pendant_nonnegative {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (ra : A → ℝ) (rb : B → ℝ)
    (rab tri : A → B → ℝ) (ell : ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hU : 0 < ∑ a, u a) (hV : 0 < ∑ b, v b)
    (ha : (∑ a, u a * ra a) = 0)
    (hb : (∑ b, v b * rb b) = 0)
    (hab : (∑ a, ∑ b, u a * v b * rab a b) = 0)
    (htri : ∀ a b, 0 ≤ tri a b)
    (hpath : ∀ a b, 2*ell = tri a b + ra a + rb b - rab a b) :
    0 ≤ ell := by
  sorry

theorem strict_pendant (ell U V S : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (h : 2*ell*U*V = S) : 0 < ell := by
  sorry

theorem minimum_is_good {T : Type*} (F : T → ℝ) (Good : T → Prop)
    (t : T) (hmin : ∀ s, F t ≤ F s)
    (hstep : ∀ s, ¬ Good s → ∃ s', F s' < F s) : Good t := by
  sorry

theorem signed_star_obstruction (ell : ℝ)
    (h : 2*ell = (1:ℝ)+1-4) : ell = -1 := by
  sorry

end NonnegativeOLS.Challenge
