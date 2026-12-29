module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public noncomputable section
namespace SokalDrop
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators

/-- The fixed intercept and the two coefficients along the conditioned meridian. -/
structure Form where
  fixed : ℝ
  axial : ℝ
  transverse : ℝ

def coord (u : ℝ) := 2*u-1
def crossCoord (u : ℝ) := Real.sqrt (1 - coord u ^ 2)
def eval (f : Form) (u : ℝ) := f.fixed + f.axial * coord u + f.transverse * crossCoord u
def diff (f g : Form) : Form :=
  ⟨f.fixed-g.fixed, f.axial-g.axial, f.transverse-g.transverse⟩
def constant (c : ℝ) : Form := ⟨c,0,0⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def point (axis azimuth : E) (u : ℝ) : E := coord u • axis + crossCoord u • azimuth
def projection (axis azimuth fixed : E) : Form := ⟨0,⟪axis,fixed⟫_ℝ,⟪azimuth,fixed⟫_ℝ⟩

variable {J : Type*} [DecidableEq J]
def direction (target : J) (known : J → E) (axis azimuth : E) (u : ℝ) (i : J) : E :=
  if i = target then point axis azimuth u else known i

/-- Forms for off-diagonal pairs. The diagonal is never compared. -/
def edge (target : J) (known : J → E) (axis azimuth : E) (i j : J) : Form :=
  if i = target then projection axis azimuth (known j)
  else if j = target then projection axis azimuth (known i)
  else constant ⟪known i, known j⟫_ℝ

def meanForm (s : Finset J) (f : J → Form) : Form :=
  ⟨(∑ i ∈ s, (f i).fixed) / s.card, (∑ i ∈ s, (f i).axial) / s.card,
    (∑ i ∈ s, (f i).transverse) / s.card⟩

def avgScore (s : Finset J) (data : J → E) (candidate : J) : ℝ :=
  (∑ i ∈ s, ⟪data candidate,data i⟫_ℝ) / s.card

def resultant (s : Finset J) (known : J → E) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, known i

/-- True requests a strict win, false permits equality under a fixed tie priority. -/
structure Constraint where
  form : Form
  strict : Bool

def accepts (strict : Bool) (value : ℝ) : Prop :=
  if strict then 0 < value else 0 ≤ value

def region (rules : List Constraint) : Set ℝ :=
  {u | ∀ rule ∈ rules, accepts rule.strict (eval rule.form u)}

/-- One winner is compared with all its competitors. Competing scores and tie priority
are fixed once the proposed prefix is given. -/
def winRules {A : Type*} (scores : A → Form) (strict : A → A → Bool)
    (winner : A) (pool : List A) : List Constraint :=
  pool.map fun other => ⟨diff (scores winner) (scores other), strict winner other⟩

/-- All comparisons on a proposed sequence of admissions after the seed. Removing
each entrant from the pool implements the successive maximum rule. -/
def admissionRules (edges : J → J → Form) (strict : J → J → Bool) (group : Finset J)
    (pool : List J) : List J → List Constraint
  | [] => []
  | w :: ws =>
      winRules (fun j => meanForm group (edges j)) strict w pool ++
      admissionRules edges strict (insert w group) (pool.erase w) ws

def admissionWins (data : J → E) (strict : J → J → Bool) (group : Finset J)
    (pool : List J) : List J → Prop
  | [] => True
  | w :: ws =>
      (∀ j ∈ pool, accepts (strict w j) (avgScore group data w - avgScore group data j)) ∧
      admissionWins data strict (insert w group) (pool.erase w) ws

/-- Pool and proposed entrants are distinct from every existing group member. -/
def eligible (group : Finset J) (pool : List J) : List J → Prop
  | [] => True
  | w :: ws => w ∈ pool ∧ (∀ j ∈ pool, j ∉ group) ∧
      eligible (insert w group) (pool.erase w) ws

/-- A proposed ordered seed and sequence of admissions through the currently tested
entrant. The seed-pair pool lists one orientation of every eligible unordered pair. -/
structure Prefix (J : Type*) where
  seed : J × J
  pairPool : List (J × J)
  remaining : List J
  previousEntrants : List J
  pairStrict : J × J → J × J → Bool
  taxonStrict : J → J → Bool

def nucleus (p : Prefix J) : Finset J := {p.seed.1,p.seed.2}
def lastGroup (p : Prefix J) : Finset J := nucleus p ∪ p.previousEntrants.toFinset

def pathRules (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E) :=
  let edges := edge target known axis azimuth
  winRules (fun pair : J × J => edges pair.1 pair.2) p.pairStrict p.seed p.pairPool ++
    admissionRules edges p.taxonStrict (nucleus p) p.remaining (p.previousEntrants ++ [target])

def pathWins (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E) : Set ℝ :=
  {u | let data := direction target known axis azimuth u
       (∀ pair ∈ p.pairPool, accepts (p.pairStrict p.seed pair)
          (⟪data p.seed.1,data p.seed.2⟫_ℝ - ⟪data pair.1,data pair.2⟫_ℝ)) ∧
         admissionWins data p.taxonStrict (nucleus p) p.remaining (p.previousEntrants ++ [target])}

def lastLevel (known : J → E) (group : Finset J) (previous : ℝ) : List J → ℝ
  | [] => previous
  | w :: ws => lastLevel known (insert w group) (avgScore group known w) ws

def previousLevel (p : Prefix J) (known : J → E) :=
  lastLevel known (nucleus p) ⟪known p.seed.1,known p.seed.2⟫_ℝ p.previousEntrants

def entryDrop (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E) (u : ℝ) :=
  previousLevel p known - avgScore (lastGroup p) (direction target known axis azimuth u) target

def quadratic (f : Form) (z : ℝ) :=
  (f.fixed-f.axial) * z^2 + 2*f.transverse*z + (f.fixed+f.axial)

def halfAngle (z : ℝ) := 1 / (1+z^2)
def betaLaw (a : ℝ) := betaMeasure a a

open Polynomial

def poly (f : Form) : ℝ[X] :=
  C (f.fixed-f.axial)*X^2 + C (2*f.transverse)*X + C (f.fixed+f.axial)

def breaks (rules : List Constraint) : Finset ℝ :=
  (rules.flatMap fun r => ((poly r.form).roots.toFinset).toList).toFinset

def gridRadius := (Real.sqrt 2)⁻¹
def cross : Fin 4 → ℝ × ℝ := ![(1,0),(0,1),(-1,0),(0,-1)]
def square : Fin 4 → ℝ × ℝ :=
  ![(gridRadius,gridRadius),(-gridRadius,gridRadius),(-gridRadius,-gridRadius),(gridRadius,-gridRadius)]

/-- Four times the first moments and the three distinct second moments. -/
def moments (f : Fin 4 → ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (∑ i, (f i).1, ∑ i, (f i).2, ∑ i, (f i).1 ^ 2, ∑ i, (f i).1*(f i).2, ∑ i, (f i).2 ^ 2)

end SokalDrop

namespace SokalDropChallenge
open SokalDrop Set MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq J]

theorem score_resultant {J : Type*} (s : Finset J) (known : J → E) (v : E) :
    (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = ⟪v, resultant s known⟫_ℝ := by
  sorry

theorem axial_score {axis azimuth : E} {ρ : ℝ} (haxis : ⟪axis,axis⟫_ℝ = 1)
    (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    ⟪point axis azimuth u, ρ • axis⟫_ℝ = ρ * coord u := by
  sorry

theorem spherical_null (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (betaLaw a) ∧ NullSingletonClass (betaLaw a) := by
  sorry

theorem fixed_group_law (a ρ x : ℝ) (hρ : 0 < ρ) :
    betaLaw a {u | ρ * coord u ≤ x} = betaLaw a (Iic ((1+x/ρ)/2)) := by
  sorry

theorem independent_candidates (a ρ x : ℝ) (ha : 0 < a) (hρ : 0 < ρ) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => betaLaw a)) {u | ∀ i, ρ * coord (u i) ≤ x} =
      (betaLaw a (Iic ((1+x/ρ)/2))) ^ m := by
  sorry

theorem zero_resultant {J : Type*} (s : Finset J) (known : J → E)
    (h : resultant s known = 0) (v : E) : (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = 0 := by
  sorry

theorem edge_eval {J : Type*} [DecidableEq J] (target : J) (known : J → E)
    (axis azimuth : E) (u : ℝ) {i j : J} (hij : i ≠ j) :
    eval (edge target known axis azimuth i j) u =
      ⟪direction target known axis azimuth u i,direction target known axis azimuth u j⟫_ℝ := by
  sorry

theorem mean_eval {J : Type*} (s : Finset J) (f : J → Form) (u : ℝ) :
    eval (meanForm s f) u = (∑ i ∈ s, eval (f i) u) / s.card := by
  sorry

theorem path_event (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hseed : p.seed.1 ≠ p.seed.2) (hpairs : ∀ q ∈ p.pairPool, q.1 ≠ q.2)
    (helig : eligible (nucleus p) p.remaining (p.previousEntrants ++ [target])) :
    pathWins p target known axis azimuth = region (pathRules p target known axis azimuth) := by
  sorry

theorem entrant_drop (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hnew : target ∉ lastGroup p) {ρ : ℝ} (hresult : resultant (lastGroup p) known = ρ • axis)
    (haxis : ⟪axis,axis⟫_ℝ = 1) (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    entryDrop p target known axis azimuth u = previousLevel p known - ρ * coord u := by
  sorry

theorem halfAngle_covers {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) :
    ∃ z : ℝ, 0 ≤ z ∧ halfAngle z = u := by
  sorry

theorem quadratic_eval (f : Form) {z : ℝ} (hz : 0 ≤ z) :
    eval f (halfAngle z) = quadratic f z / (1+z^2) := by
  sorry

theorem polynomial_region (rules : List Constraint) {z : ℝ} (hz : 0 ≤ z) :
    halfAngle z ∈ region rules ↔
      ∀ r ∈ rules, accepts r.strict (quadratic r.form z) := by
  sorry

theorem break_count (rules : List Constraint) : (breaks rules).card ≤ 2*rules.length := by
  sorry

theorem constant_on_gaps (rules : List Constraint) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, z ∉ breaks rules) :
    halfAngle x ∈ region rules ↔ halfAngle y ∈ region rules := by
  sorry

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
  sorry

theorem exact_cut (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (ρ previous α : ℝ) (hρ : 0 < ρ) (hα : 0 < α)
    (hα' : α < 1) (rules : List Constraint) (hpos : ν (region rules) ≠ 0) :
    ∃ cut : ℝ, (ProbabilityTheory.cond ν (region rules)) {u | cut ≤ previous - ρ * coord u} =
      ENNReal.ofReal α := by
  sorry

theorem exact_pvalue (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    μ {x | cdf μ x ≤ α} = ENNReal.ofReal α := by
  sorry

theorem scan_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (alerts : Fin m → Set Ω) (budget : Fin m → ℝ≥0∞) (h : ∀ i, μ (alerts i) ≤ budget i) :
    μ (⋃ i, alerts i) ≤ ∑ i, budget i := by
  sorry

theorem covariance_insufficient :
    (∀ i, (cross i).1 ^ 2 + (cross i).2 ^ 2 = 1 ∧ (square i).1 ^ 2 + (square i).2 ^ 2 = 1) ∧
    moments cross = (0,0,2,0,2) ∧ moments square = (0,0,2,0,2) ∧
    (Finset.univ.filter (fun i => (cross i).1 = 0)).card = 2 ∧
    (Finset.univ.filter (fun i => (square i).1 = 0)).card = 0 := by
  sorry

end SokalDropChallenge
