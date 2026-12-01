module
public import SokalDrop.Greedy
public import SokalDrop.Roots
public import SokalDrop.Counterexample

public noncomputable section

namespace SokalDropChallenge
open SokalDrop Set MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq J]

theorem score_resultant {J : Type*} (s : Finset J) (known : J → E) (v : E) :
    (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = ⟪v, resultant s known⟫_ℝ := by
  exact SokalDrop.score_resultant s known v

theorem axial_score {axis azimuth : E} {ρ : ℝ} (haxis : ⟪axis,axis⟫_ℝ = 1)
    (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    ⟪point axis azimuth u, ρ • axis⟫_ℝ = ρ * coord u := by
  exact SokalDrop.axial_score haxis haz u

theorem spherical_null (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (betaLaw a) ∧ NullSingletonClass (betaLaw a) := by
  exact SokalDrop.spherical_null a ha

theorem fixed_group_law (a ρ x : ℝ) (hρ : 0 < ρ) :
    betaLaw a {u | ρ * coord u ≤ x} = betaLaw a (Iic ((1+x/ρ)/2)) := by
  exact SokalDrop.fixed_group_law a ρ x hρ

theorem independent_candidates (a ρ x : ℝ) (ha : 0 < a) (hρ : 0 < ρ) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => betaLaw a)) {u | ∀ i, ρ * coord (u i) ≤ x} =
      (betaLaw a (Iic ((1+x/ρ)/2))) ^ m := by
  exact SokalDrop.independent_candidates a ρ x ha hρ m

theorem zero_resultant {J : Type*} (s : Finset J) (known : J → E)
    (h : resultant s known = 0) (v : E) : (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = 0 := by
  exact SokalDrop.zero_resultant s known h v

theorem edge_eval {J : Type*} [DecidableEq J] (target : J) (known : J → E)
    (axis azimuth : E) (u : ℝ) {i j : J} (hij : i ≠ j) :
    eval (edge target known axis azimuth i j) u =
      ⟪direction target known axis azimuth u i,direction target known axis azimuth u j⟫_ℝ := by
  exact SokalDrop.edge_eval target known axis azimuth u hij

theorem mean_eval {J : Type*} (s : Finset J) (f : J → Form) (u : ℝ) :
    eval (meanForm s f) u = (∑ i ∈ s, eval (f i) u) / s.card := by
  exact SokalDrop.mean_eval s f u

theorem path_event (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hseed : p.seed.1 ≠ p.seed.2) (hpairs : ∀ q ∈ p.pairPool, q.1 ≠ q.2)
    (helig : eligible (nucleus p) p.remaining (p.previousEntrants ++ [target])) :
    pathWins p target known axis azimuth = region (pathRules p target known axis azimuth) := by
  exact SokalDrop.path_event p target known axis azimuth hseed hpairs helig

theorem entrant_drop (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hnew : target ∉ lastGroup p) {ρ : ℝ} (hresult : resultant (lastGroup p) known = ρ • axis)
    (haxis : ⟪axis,axis⟫_ℝ = 1) (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    entryDrop p target known axis azimuth u = previousLevel p known - ρ * coord u := by
  exact SokalDrop.entrant_drop p target known axis azimuth hnew hresult haxis haz u

theorem halfAngle_covers {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) :
    ∃ z : ℝ, 0 ≤ z ∧ halfAngle z = u := by
  exact SokalDrop.halfAngle_covers hu h1

theorem quadratic_eval (f : Form) {z : ℝ} (hz : 0 ≤ z) :
    eval f (halfAngle z) = quadratic f z / (1+z^2) := by
  exact SokalDrop.quadratic_eval f hz

theorem polynomial_region (rules : List Constraint) {z : ℝ} (hz : 0 ≤ z) :
    halfAngle z ∈ region rules ↔
      ∀ r ∈ rules, accepts r.strict (quadratic r.form z) := by
  exact SokalDrop.polynomial_region rules hz

theorem break_count (rules : List Constraint) : (breaks rules).card ≤ 2*rules.length := by
  exact SokalDrop.break_count rules

theorem constant_on_gaps (rules : List Constraint) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, z ∉ breaks rules) :
    halfAngle x ∈ region rules ↔ halfAngle y ∈ region rules := by
  exact SokalDrop.constant_on_gaps rules hx hxy h

theorem greedy_tail (ν : Measure ℝ) (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hseed : p.seed.1 ≠ p.seed.2) (hpairs : ∀ q ∈ p.pairPool, q.1 ≠ q.2)
    (helig : eligible (nucleus p) p.remaining (p.previousEntrants ++ [target]))
    (hnew : target ∉ lastGroup p) {ρ : ℝ} (hρ : 0 < ρ)
    (hresult : resultant (lastGroup p) known = ρ • axis)
    (haxis : ⟪axis,axis⟫_ℝ = 1) (haz : ⟪azimuth,axis⟫_ℝ = 0) (cut : ℝ) :
    let R := region (pathRules p target known axis azimuth)
    (ProbabilityTheory.cond ν (pathWins p target known axis azimuth))
        {u | cut ≤ entryDrop p target known axis azimuth u} =
      ν (R ∩ Iic ((1+(previousLevel p known-cut)/ρ)/2)) / ν R := by
  exact SokalDrop.greedy_tail ν p target known axis azimuth hseed hpairs helig hnew hρ hresult haxis haz cut

theorem exact_cut (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (ρ previous α : ℝ) (hρ : 0 < ρ) (hα : 0 < α)
    (hα' : α < 1) (rules : List Constraint) (hpos : ν (region rules) ≠ 0) :
    ∃ cut : ℝ, (ProbabilityTheory.cond ν (region rules)) {u | cut ≤ previous - ρ * coord u} =
      ENNReal.ofReal α := by
  exact SokalDrop.exact_cut ν ρ previous α hρ hα hα' rules hpos

theorem exact_pvalue (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    μ {x | cdf μ x ≤ α} = ENNReal.ofReal α := by
  exact SokalDrop.exact_pvalue μ hα hα'

theorem scan_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (alerts : Fin m → Set Ω) (budget : Fin m → ℝ≥0∞) (h : ∀ i, μ (alerts i) ≤ budget i) :
    μ (⋃ i, alerts i) ≤ ∑ i, budget i := by
  exact SokalDrop.scan_bound μ alerts budget h

theorem covariance_insufficient :
    (∀ i, (cross i).1 ^ 2 + (cross i).2 ^ 2 = 1 ∧ (square i).1 ^ 2 + (square i).2 ^ 2 = 1) ∧
    moments cross = (0,0,2,0,2) ∧ moments square = (0,0,2,0,2) ∧
    (Finset.univ.filter (fun i => (cross i).1 = 0)).card = 2 ∧
    (Finset.univ.filter (fun i => (square i).1 = 0)).card = 0 := by
  exact SokalDrop.covariance_insufficient

end SokalDropChallenge
