import Mathlib

/-! Independent statements; intentional holes only in this file. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open Set Filter
open scoped Topology

namespace RatioCrossings

/-- Increasing to one peak and decreasing thereafter, on the positive half-line. -/
def StrictUnimodal (f : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ StrictMonoOn f (Set.Ioc 0 p) ∧ StrictAntiOn f (Set.Ici p)

/-- The source parameters are `r = 1-a`, `s = 1-b`. -/
def Admissible (a b : ℝ) : Prop := 0 < b ∧ b < a ∧ a < 1

/-- Logarithm of the two-rate moment-generating function. -/
def logCoshCurve (a x : ℝ) : ℝ := x + Real.log (Real.cosh (a*x))

/-- Ordinary inverse transport; its inverse and differentiability properties are proved below. -/
def transport (a b x : ℝ) : ℝ :=
  Function.invFun (logCoshCurve b) (logCoshCurve a x)

/-- The moment-generating function in the source, in the parameter a=1-r. -/
def moment (a x : ℝ) : ℝ := Real.exp x * Real.cosh (a*x)

def step (a x : ℝ) : ℝ := a * Real.tanh (a*x)

def speed (a b x : ℝ) : ℝ :=
  (1 + step a x) / (1 + step b (transport a b x))

def curvature (a b x : ℝ) : ℝ :=
  (a^2 - (step a x)^2 -
    (b^2 - (step b (transport a b x))^2) * (speed a b x)^2) /
      (1 + step b (transport a b x))

/-- Elasticity of the inverse transport, away from zero. -/
def elasticity (a b x : ℝ) : ℝ := x * speed a b x / transport a b x

/-- Ratio studied by McGahan. The theorem concerns x>0 and B>1. -/
def ratio (a b B x : ℝ) : ℝ := transport a b x / transport a b (B*x)

def lhs (a b B x : ℝ) : ℝ :=
  transport a b (B*x) * speed a b x /
    (B * transport a b x * speed a b (B*x)) - 1

/-- This is the printed RHS after identifying lowercase b with the scaling parameter B. -/
def rhs (a b B x : ℝ) : ℝ :=
  (1/B-1) * (transport a b (B*x)/transport a b x) *
    (speed a b x/speed a b (B*x)) + B-1

end RatioCrossings
-- END SHARED DEFINITIONS

noncomputable section
open Set Filter RatioCrossings
open scoped Topology
namespace RatioCrossingsChallenge

theorem single_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ lhs a b B c=0 ∧
      (∀ x, 0<x → x<c → lhs a b B x<0) ∧
      (∀ x, c<x → 0<lhs a b B x) := by
  sorry

theorem exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ lhs a b B x=0 := by
  sorry

theorem rhs_exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ rhs a b B x=0 := by
  sorry

theorem ratio_valley {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ StrictAntiOn (ratio a b B) (Ioc 0 c) ∧
      StrictMonoOn (ratio a b B) (Ici c) := by
  sorry

theorem ratio_no_three_equal_levels {a b B x y z : ℝ}
    (h : Admissible a b) (hB : 1<B) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (hlevel : ratio a b B x=ratio a b B y) : ratio a b B y≠ratio a b B z := by
  sorry

theorem lhs_rhs_limit {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (lhs a b B) atTop (𝓝 0) ∧ Tendsto (rhs a b B) atTop (𝓝 0) := by
  sorry

theorem ratio_below_endpoint {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) : 0<ratio a b B x ∧ ratio a b B x<1/B := by
  sorry

theorem ratio_endpoint_limits {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (ratio a b B) (𝓝[>] 0) (𝓝 (1/B)) ∧
      Tendsto (ratio a b B) atTop (𝓝 (1/B)) := by
  sorry

theorem curvature_log_strict {a b : ℝ} (h : Admissible a b)
    {x : ℝ} (hx : 0 < x) (hH : 0 < curvature a b x) :
    curvature a b x * deriv (deriv (curvature a b)) x -
      (deriv (curvature a b) x)^2 < 0 := by
  sorry

theorem unique_inflection {a b : ℝ} (h : Admissible a b) :
    ∃ t, 0 < t ∧ curvature a b t = 0 ∧
      (∀ x, 0 < x → x < t → 0 < curvature a b x) ∧
      (∀ x, t < x → curvature a b x < 0) := by
  sorry

theorem elasticity_unimodal {a b : ℝ} (h : Admissible a b) :
    ∃ p, StrictUnimodal (elasticity a b) p := by
  sorry

theorem elasticity_gt_one {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    1 < elasticity a b x := by
  sorry

theorem transport_moment {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    moment b (transport a b x) = moment a x := by
  sorry

theorem ratio_level_fibres {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧
      (∀ x : ℝ, 0<x → ratio a b B c≤ratio a b B x ∧
        (ratio a b B x=ratio a b B c ↔ x=c)) ∧
      (∀ C : ℝ, ratio a b B c<C → C<1/B →
        ∃ l r : ℝ, 0<l ∧ l<c ∧ c<r ∧ ratio a b B l=C ∧ ratio a b B r=C ∧
          (∀ x : ℝ, 0<x → (ratio a b B x=C ↔ x=l ∨ x=r))) ∧
      (∀ C : ℝ, (C<ratio a b B c ∨ 1/B≤C) →
        ∀ x : ℝ, 0<x → ratio a b B x≠C) := by
  sorry

end RatioCrossingsChallenge
