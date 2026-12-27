import RatioCrossings.Main

/-! Complete proof-script draft; compilation has not been run. -/

noncomputable section
open Set Filter RatioCrossings
open scoped Topology
namespace RatioCrossingsChallenge

theorem single_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ lhs a b B c=0 ∧
      (∀ x, 0<x → x<c → lhs a b B x<0) ∧
      (∀ x, c<x → 0<lhs a b B x) := by
  exact RatioCrossings.single_crossing h hB

theorem exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ lhs a b B x=0 := by
  exact RatioCrossings.exactly_one_crossing h hB

theorem rhs_exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ rhs a b B x=0 := by
  exact RatioCrossings.rhs_exactly_one_crossing h hB

theorem ratio_valley {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ StrictAntiOn (ratio a b B) (Ioc 0 c) ∧
      StrictMonoOn (ratio a b B) (Ici c) := by
  exact RatioCrossings.ratio_valley h hB

theorem ratio_no_three_equal_levels {a b B x y z : ℝ}
    (h : Admissible a b) (hB : 1<B) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (hlevel : ratio a b B x=ratio a b B y) : ratio a b B y≠ratio a b B z := by
  exact RatioCrossings.ratio_no_three_equal_levels h hB hx hxy hyz hlevel

theorem lhs_rhs_limit {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (lhs a b B) atTop (𝓝 0) ∧ Tendsto (rhs a b B) atTop (𝓝 0) := by
  exact RatioCrossings.lhs_rhs_limit h hB

theorem ratio_below_endpoint {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) : 0<ratio a b B x ∧ ratio a b B x<1/B := by
  exact RatioCrossings.ratio_below_endpoint h hB hx

theorem ratio_endpoint_limits {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (ratio a b B) (𝓝[>] 0) (𝓝 (1/B)) ∧
      Tendsto (ratio a b B) atTop (𝓝 (1/B)) := by
  exact RatioCrossings.ratio_endpoint_limits h hB

theorem curvature_log_strict {a b : ℝ} (h : Admissible a b)
    {x : ℝ} (hx : 0 < x) (hH : 0 < curvature a b x) :
    curvature a b x * deriv (deriv (curvature a b)) x -
      (deriv (curvature a b) x)^2 < 0 := by
  exact RatioCrossings.curvature_log_strict h hx hH

theorem unique_inflection {a b : ℝ} (h : Admissible a b) :
    ∃ t, 0 < t ∧ curvature a b t = 0 ∧
      (∀ x, 0 < x → x < t → 0 < curvature a b x) ∧
      (∀ x, t < x → curvature a b x < 0) := by
  exact RatioCrossings.unique_inflection h

theorem elasticity_unimodal {a b : ℝ} (h : Admissible a b) :
    ∃ p, StrictUnimodal (elasticity a b) p := by
  exact RatioCrossings.elasticity_unimodal h

theorem elasticity_gt_one {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    1 < elasticity a b x := by
  exact RatioCrossings.elasticity_gt_one h hx

theorem transport_moment {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    moment b (transport a b x) = moment a x := by
  exact RatioCrossings.transport_moment h x

theorem ratio_level_fibres {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧
      (∀ x : ℝ, 0<x → ratio a b B c≤ratio a b B x ∧
        (ratio a b B x=ratio a b B c ↔ x=c)) ∧
      (∀ C : ℝ, ratio a b B c<C → C<1/B →
        ∃ l r : ℝ, 0<l ∧ l<c ∧ c<r ∧ ratio a b B l=C ∧ ratio a b B r=C ∧
          (∀ x : ℝ, 0<x → (ratio a b B x=C ↔ x=l ∨ x=r))) ∧
      (∀ C : ℝ, (C<ratio a b B c ∨ 1/B≤C) →
        ∀ x : ℝ, 0<x → ratio a b B x≠C) := by
  exact RatioCrossings.ratio_level_fibres h hB

end RatioCrossingsChallenge
