import Mathlib

/-! Independent statement challenge. Intentional theorem placeholders only. -/

noncomputable section
open scoped BigOperators

namespace BookPCAChallenge

structure Sample (I K : Type*) where
  x : I → ℝ
  y : I → ℝ
  page : I → K
  weight : I → ℝ

def Nonnegative {I K : Type*} (D : Sample I K) : Prop :=
  (∀ i, 0 ≤ D.y i) ∧ (∀ i, 0 ≤ D.weight i)

def denom (s : ℝ) : ℝ := 1 + s ^ 2

/-- Actual squared book distance from observation i to the signed pair-plane point (X,Z).
Positive Z belongs to page j; negative Z belongs to page k. -/
def pairCost {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (X Z : ℝ) (i : I) : ℝ :=
  (X - D.x i) ^ 2 + if D.page i = j then (Z - D.y i) ^ 2
    else if D.page i = k then (Z + D.y i) ^ 2 else (|Z| + D.y i) ^ 2

def foreignProjection (δ y s : ℝ) : ℝ :=
  if s * y ≤ δ then (δ - s * y) / denom s
  else if δ ≤ -(s * y) then (δ + s * y) / denom s else 0

def foreignResidual (δ y s : ℝ) : ℝ :=
  if s * y ≤ δ then (s * δ + y) ^ 2 / denom s
  else if δ ≤ -(s * y) then (s * δ - y) ^ 2 / denom s else δ ^ 2 + y ^ 2

def projection {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : ℝ :=
  if D.page i = j then (D.x i - b + s * D.y i) / denom s
  else if D.page i = k then (D.x i - b - s * D.y i) / denom s
  else foreignProjection (D.x i - b) (D.y i) s

def residual {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : ℝ :=
  if D.page i = j then (s * (D.x i - b) - D.y i) ^ 2 / denom s
  else if D.page i = k then (s * (D.x i - b) + D.y i) ^ 2 / denom s
  else foreignResidual (D.x i - b) (D.y i) s

def crossingLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (b s : ℝ) : ℝ :=
  ∑ i, D.weight i * residual D j k b s i

def horizontalLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j : K) (h : ℝ) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then (h - D.y i) ^ 2 else (h + D.y i) ^ 2)

def verticalLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (b : ℝ) : ℝ :=
  ∑ i, D.weight i * ((b - D.x i) ^ 2 +
    if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2)

inductive Side where
  | minus | middle | plus
  deriving DecidableEq, Fintype

def Side.sign : Side → ℝ
  | .minus => -1 | .middle => 0 | .plus => 1

def pieceResidual (δ y s : ℝ) : Side → ℝ
  | .minus => (s * δ - y) ^ 2 / denom s
  | .middle => δ ^ 2 + y ^ 2
  | .plus => (s * δ + y) ^ 2 / denom s

def ValidRegime {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (g : I → Side) (b s : ℝ) : Prop := ∀ i,
  if D.page i = j then g i = .minus
  else if D.page i = k then g i = .plus
  else match g i with
    | .minus => D.x i + s * D.y i ≤ b
    | .middle => D.x i - s * D.y i ≤ b ∧ b ≤ D.x i + s * D.y i
    | .plus => b ≤ D.x i - s * D.y i

def canonicalRegime {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : Side :=
  if D.page i = j then .minus else if D.page i = k then .plus
  else if s * D.y i ≤ D.x i - b then .plus
  else if D.x i - b ≤ -(s * D.y i) then .minus else .middle

structure Moments where
  a0 : ℝ
  a2 : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

def moments {I K : Type*} [Fintype I] (D : Sample I K) (g : I → Side) : Moments where
  a0 := ∑ i, if g i = .middle then D.weight i else 0
  a2 := ∑ i, D.weight i
  b0 := ∑ i, if g i = .middle then D.weight i * D.x i else 0
  b1 := ∑ i, D.weight i * (g i).sign * D.y i
  b2 := ∑ i, D.weight i * D.x i
  c0 := ∑ i, D.weight i * ((if g i = .middle then D.x i ^ 2 else 0) + D.y i ^ 2)
  c1 := 2 * ∑ i, D.weight i * (g i).sign * D.x i * D.y i
  c2 := ∑ i, D.weight i * (D.x i ^ 2 + if g i = .middle then D.y i ^ 2 else 0)

def A (M : Moments) (s : ℝ) : ℝ := M.a0 + M.a2 * s ^ 2

def B (M : Moments) (s : ℝ) : ℝ := M.b0 + M.b1 * s + M.b2 * s ^ 2

def C (M : Moments) (s : ℝ) : ℝ := M.c0 + M.c1 * s + M.c2 * s ^ 2

def quadratic (M : Moments) (b s : ℝ) : ℝ :=
  (A M s * b ^ 2 - 2 * B M s * b + C M s) / denom s

/-- A tagged arrangement line x_i ± s y_i; true is the plus sign. -/
def lineValue {I K : Type*} (D : Sample I K) (t : I × Bool) (s : ℝ) : ℝ :=
  D.x t.1 + (if t.2 then D.y t.1 else -D.y t.1) * s

noncomputable def lowerTags {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) : Finset (I × Bool) := by
  classical
  exact Finset.univ.filter fun t => D.page t.1 ≠ j ∧ D.page t.1 ≠ k ∧
    ((g t.1 = .minus ∧ t.2 = true) ∨ (g t.1 = .middle ∧ t.2 = false))

noncomputable def upperTags {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) : Finset (I × Bool) := by
  classical
  exact Finset.univ.filter fun t => D.page t.1 ≠ j ∧ D.page t.1 ≠ k ∧
    ((g t.1 = .plus ∧ t.2 = false) ∨ (g t.1 = .middle ∧ t.2 = true))

def IntervalFeasible {T : Type*} (L U : Finset T) (f : T → ℝ) (b : ℝ) : Prop :=
  (∀ t ∈ L, f t ≤ b) ∧ (∀ t ∈ U, b ≤ f t)

/-- A branch is the stationary intercept or one tagged arrangement boundary. -/
inductive Branch (I : Type*) where
  | stationary
  | boundary (tag : I × Bool)
  deriving DecidableEq, Fintype

def branchIntercept {I K : Type*} (D : Sample I K) (M : Moments)
    (br : Branch I) (s : ℝ) : ℝ :=
  match br with
  | .stationary => B M s / A M s
  | .boundary t => lineValue D t s

end BookPCAChallenge
end

noncomputable section
open Polynomial Filter
namespace BookPCAChallenge
variable {I K : Type*} [Fintype I] [DecidableEq K]

/-- Unit normal (a,c), offset r, and independently chosen projection parameters. -/
abbrev Frame (I : Type*) := (ℝ × ℝ) × (ℝ × (I → ℝ))

def frameLoss (D : Sample I K) (j k : K) (q : Frame I) : ℝ :=
  ∑ i, D.weight i * pairCost D j k
    (q.2.1 * q.1.1 - q.2.2 i * q.1.2)
    (q.2.1 * q.1.2 + q.2.2 i * q.1.1) i

def UnitFrame (q : Frame I) : Prop := q.1.1 ^ 2 + q.1.2 ^ 2 = 1

def frameBox (M T : ℝ) : Set (Frame I) :=
  {q | UnitFrame q} ∩
    ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.Icc (-M) M ×ˢ Set.pi Set.univ (fun _ : I => Set.Icc (-T) T)))

/-- Compatibility with the two chosen pages is separate from interval inequalities. -/
def PageCompatible (D : Sample I K) (j k : K) (g : I → Side) : Prop :=
  (∀ i, D.page i = j → g i = .minus) ∧
  (∀ i, D.page i ≠ j → D.page i = k → g i = .plus)

def polyA (M : Moments) : Polynomial ℝ := Polynomial.C M.a0 + Polynomial.C M.a2 * X ^ 2
def polyB (M : Moments) : Polynomial ℝ := Polynomial.C M.b0 + Polynomial.C M.b1 * X + Polynomial.C M.b2 * X ^ 2
def polyC (M : Moments) : Polynomial ℝ := Polynomial.C M.c0 + Polynomial.C M.c1 * X + Polynomial.C M.c2 * X ^ 2
def polyDenom : Polynomial ℝ := 1 + X ^ 2

def polyLine {I K : Type*} (D : Sample I K) (t : I × Bool) : Polynomial ℝ :=
  Polynomial.C (D.x t.1) + Polynomial.C (if t.2 then D.y t.1 else -D.y t.1) * X

def branchNumerator {I K : Type*} (D : Sample I K) (M : Moments) : Branch I → Polynomial ℝ
  | .stationary => polyA M * polyC M - polyB M ^ 2
  | .boundary t => polyA M * polyLine D t ^ 2 - 2 * polyB M * polyLine D t + polyC M

def branchDenominator {I : Type*} (M : Moments) : Branch I → Polynomial ℝ
  | .stationary => polyA M * polyDenom
  | .boundary _ => polyDenom

def lowerPolynomial {I K : Type*} (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) : Polynomial ℝ :=
  match br with
  | .stationary => polyB M - polyA M * polyLine D t
  | .boundary u => polyLine D u - polyLine D t

def upperPolynomial {I K : Type*} (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) : Polynomial ℝ :=
  match br with
  | .stationary => polyA M * polyLine D t - polyB M
  | .boundary u => polyLine D t - polyLine D u

noncomputable def branchGuards {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I) : Finset (Polynomial ℝ) := by
  classical
  exact (lowerTags D j k g).image (lowerPolynomial D (moments D g) br) ∪
    (upperTags D j k g).image (upperPolynomial D (moments D g) br)

structure RationalProblem where
  numerator : Polynomial ℝ
  denominator : Polynomial ℝ
  guards : Finset (Polynomial ℝ)

def RationalProblem.value (P : RationalProblem) (s : ℝ) := P.numerator.eval s / P.denominator.eval s

def RationalProblem.Feasible (P : RationalProblem) (s : ℝ) : Prop :=
  0 < s ∧ ∀ p ∈ P.guards, 0 ≤ p.eval s

def RationalProblem.stationary (P : RationalProblem) : Polynomial ℝ :=
  P.numerator.derivative * P.denominator - P.numerator * P.denominator.derivative

def branchProblem {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I) : RationalProblem :=
  ⟨branchNumerator D (moments D g) br, branchDenominator (moments D g) br,
    branchGuards D j k g br⟩

/-- Only used when the rational objective is constant: any feasible sample is enough.
The executable implementation obtains it by real-root sign decomposition. -/
noncomputable def RationalProblem.seed (P : RationalProblem) : Finset ℝ := by
  classical
  exact if h : ∃ s, P.Feasible s then {Classical.choose h} else ∅

/-- Finite exact candidate set. Zero polynomials have no roots in `Polynomial.roots`.
A constant branch contributes one feasible seed, not an infinite stationary set. -/
noncomputable def RationalProblem.candidates (P : RationalProblem) : Finset ℝ := by
  classical
  exact (((P.guards.biUnion (fun p => p.roots.toFinset)) ∪ P.stationary.roots.toFinset) ∪
    (if P.stationary = 0 then P.seed else ∅)).filter P.Feasible

inductive LineModel (K : Type*) where
  | horizontal (page : K) (height : ℝ)
  | vertical (first second : K) (intercept : ℝ)
  | crossing (first second : K) (intercept slope : ℝ)

def LineModel.Valid {K : Type*} : LineModel K → Prop
  | .horizontal _ h => 0 ≤ h
  | .vertical j k _ => j ≠ k
  | .crossing j k _ s => j ≠ k ∧ 0 < s

def LineModel.loss {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) : LineModel K → ℝ
  | .horizontal j h => horizontalLoss D j h
  | .vertical j k b => verticalLoss D j k b
  | .crossing j k b s => crossingLoss D j k b s

def totalWeight {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := ∑ i, D.weight i

def weightedX {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := ∑ i, D.weight i * D.x i

def signedHeight {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) (j : K) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then D.y i else -D.y i)

def bestHeight {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) (j : K) : ℝ :=
  max (signedHeight D j / totalWeight D) 0

def bestIntercept {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := weightedX D / totalWeight D

def verticalProjection {I K : Type*} [DecidableEq K] (D : Sample I K) (j k : K) (i : I) : ℝ :=
  if D.page i = j then D.y i else if D.page i = k then -D.y i else 0

noncomputable def candidateModels [Fintype K] (D : Sample I K) : Finset (LineModel K) := by
  classical
  let pairs : Finset (K × K) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let horizontal := Finset.univ.image (fun j : K => LineModel.horizontal j (bestHeight D j))
  let vertical := pairs.image (fun p => LineModel.vertical p.1 p.2 (bestIntercept D))
  let crossing := pairs.biUnion fun p => (Finset.univ : Finset (I → Side)).biUnion fun g =>
    if PageCompatible D p.1 p.2 g then (Finset.univ : Finset (Branch I)).biUnion fun br =>
      (branchProblem D p.1 p.2 g br).candidates.image fun s =>
        LineModel.crossing p.1 p.2 (branchIntercept D (moments D g) br s) s
    else ∅
  exact horizontal ∪ vertical ∪ crossing

/-- Spine representatives with different page labels are identified by zero distance. -/
structure BookPoint (K : Type*) where
  page : K
  x : ℝ
  y : ℝ

def BookPoint.Valid {K : Type*} (p : BookPoint K) : Prop := 0 ≤ p.y

def bookSquared {K : Type*} [DecidableEq K] (p q : BookPoint K) : ℝ :=
  (p.x - q.x) ^ 2 + (if p.page = q.page then (p.y - q.y) ^ 2 else (p.y + q.y) ^ 2)

def planePoint {K : Type*} (j k : K) (X Z : ℝ) : BookPoint K :=
  ⟨if 0 ≤ Z then j else k, X, |Z|⟩

def observation {I K : Type*} (D : Sample I K) (i : I) : BookPoint K := ⟨D.page i, D.x i, D.y i⟩

/- Lemma 1 -/
theorem actual_book_cost (D : Sample I K) (j k : K) (hjk : j ≠ k) (X Z : ℝ) (i : I) :
    bookSquared (planePoint j k X Z) (observation D i) = pairCost D j k X Z i := by
  sorry

/- Lemma 1 -/
theorem pair_plane_isometry (j k : K) (hjk : j ≠ k) (X Z X' Z' : ℝ) :
    bookSquared (planePoint j k X Z) (planePoint j k X' Z') = (X - X') ^ 2 + (Z - Z') ^ 2 := by
  sorry

/- Lemma 1 -/
theorem affine_path_metric (j k : K) (hjk : j ≠ k) (x z u v t t' : ℝ) :
    bookSquared (planePoint j k (x + t * u) (z + t * v))
      (planePoint j k (x + t' * u) (z + t' * v)) = (t - t') ^ 2 * (u ^ 2 + v ^ 2) := by
  sorry

/- Lemma 1 -/
theorem endpoints_in_plane (j₀ k₀ : K) (h₀ : j₀ ≠ k₀)
    (p q : BookPoint K) (hp : p.Valid) (hq : q.Valid) :
    ∃ j k, j ≠ k ∧ ∃ z z',
      bookSquared (planePoint j k p.x z) p = 0 ∧ bookSquared (planePoint j k q.x z') q = 0 := by
  sorry

/- Proposition 2 -/
theorem crossing_projection (D : Sample I K) (j k : K) (b s : ℝ)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (i : I) :
    pairCost D j k (b + projection D j k b s i)
      (s * projection D j k b s i) i = residual D j k b s i ∧
    ∀ t, residual D j k b s i ≤ pairCost D j k (b + t) (s * t) i := by
  sorry

/- Proposition 2 -/
theorem finite_segment_recovery [Fintype I] (D : Sample I K) (j k : K) (b s : ℝ)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ i,
      (∀ t ∈ Set.Icc lo hi, residual D j k b s i ≤ pairCost D j k (b + t) (s * t) i) ∧
      ∃ t ∈ Set.Icc lo hi, pairCost D j k (b + t) (s * t) i = residual D j k b s i := by
  sorry

/- Proposition 2 -/
theorem horizontal_projection (D : Sample I K) (j k : K) (h : ℝ) (hh : 0 ≤ h) (i : I) :
    pairCost D j k (D.x i) h i =
      (if D.page i = j then (h - D.y i) ^ 2 else (h + D.y i) ^ 2) ∧
    ∀ X, pairCost D j k (D.x i) h i ≤ pairCost D j k X h i := by
  sorry

/- Proposition 2 -/
theorem vertical_projection (D : Sample I K) (j k : K) (b : ℝ) (hy : ∀ i, 0 ≤ D.y i) (i : I) :
    pairCost D j k b (verticalProjection D j k i) i =
      (b - D.x i) ^ 2 + (if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2) ∧
    ∀ Z, (b - D.x i) ^ 2 + (if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2) ≤
      pairCost D j k b Z i := by
  sorry

/- Theorem 3 -/
theorem pairCost_bounds (D : Sample I K) (j k : K) (X Z : ℝ) (i : I) :
    X ^ 2 + Z ^ 2 ≤ 2 * pairCost D j k X Z i + 2 * (D.x i ^ 2 + D.y i ^ 2) ∧
    pairCost D j k X Z i ≤ 2 * (X ^ 2 + Z ^ 2) + 2 * (D.x i ^ 2 + D.y i ^ 2) := by
  sorry

/- Theorem 3 -/
theorem compact_frame_minimum (D : Sample I K) (j k : K)
    (hw : ∀ i, 0 ≤ D.weight i) (i₀ : I) (hwi : 0 < D.weight i₀)
    (R M T : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hdata : ∀ i, D.x i ^ 2 + D.y i ^ 2 ≤ R ^ 2)
    (hoff : 2 * (∑ i, D.weight i * D.y i ^ 2) + 2 * D.weight i₀ * R ^ 2 ≤
      D.weight i₀ * M ^ 2)
    (hparam : 4 * M ^ 2 + 6 * R ^ 2 ≤ T ^ 2) :
    ∃ q : Frame I, UnitFrame q ∧ ∀ q' : Frame I, UnitFrame q' →
      frameLoss D j k q ≤ frameLoss D j k q' := by
  sorry

/- Theorem 3 -/
theorem exists_frame_minimum (D : Sample I K) (j k : K)
    (hw : ∀ i, 0 ≤ D.weight i) (i₀ : I) (hwi : 0 < D.weight i₀) :
    ∃ q : Frame I, UnitFrame q ∧ ∀ q' : Frame I, UnitFrame q' →
      frameLoss D j k q ≤ frameLoss D j k q' := by
  sorry

/- Theorem 3 -/
theorem model_to_frame (D : Sample I K) (hD : Nonnegative D)
    (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) (m : LineModel K) (hm : m.Valid) :
    ∃ j k, j ≠ k ∧ ∃ q : Frame I, UnitFrame q ∧ frameLoss D j k q = m.loss D := by
  sorry

/- Theorem 3 -/
theorem frame_to_model (D : Sample I K) (hD : Nonnegative D)
    (j k : K) (hjk : j ≠ k) (q : Frame I) (hq : UnitFrame q) :
    ∃ m : LineModel K, m.Valid ∧ m.loss D ≤ frameLoss D j k q := by
  sorry

/- Theorem 3 -/
theorem exists_optimal_model [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (i₀ : I) (hi : 0 < D.weight i₀) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m : LineModel K, m.Valid ∧ ∀ m', m'.Valid → m.loss D ≤ m'.loss D := by
  sorry

/- Lemma 4 -/
theorem canonical_valid (D : Sample I K) (j k : K) (b s : ℝ) :
    ValidRegime D j k (canonicalRegime D j k b s) b s := by
  sorry

/- Lemma 4 -/
theorem regime_residual (D : Sample I K) (j k : K) (b s : ℝ) (g : I → Side)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (hg : ValidRegime D j k g b s) (i : I) :
    residual D j k b s i = pieceResidual (D.x i - b) (D.y i) s (g i) := by
  sorry

/- Lemma 4 -/
theorem regime_interval [Fintype I] (D : Sample I K) (j k : K) (g : I → Side) (b s : ℝ) :
    ValidRegime D j k g b s ↔ PageCompatible D j k g ∧
      IntervalFeasible (lowerTags D j k g) (upperTags D j k g) (fun t => lineValue D t s) b := by
  sorry

/- Lemma 4 -/
theorem regime_quadratic [Fintype I] (D : Sample I K) (j k : K) (b s : ℝ) (g : I → Side)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (hg : ValidRegime D j k g b s) :
    crossingLoss D j k b s = quadratic (moments D g) b s := by
  sorry

/- Lemma 4 -/
theorem A_positive [Fintype I] (D : Sample I K) (g : I → Side)
    (hw : ∀ i, 0 ≤ D.weight i) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s) :
    0 < A (moments D g) s := by
  sorry

/- Theorem 5 -/
theorem intercept_branch_reduction (D : Sample I K) (j k : K) (g : I → Side) (b s : ℝ)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (hs : 0 < s)
    (hg : ValidRegime D j k g b s) :
    ∃ br : Branch I,
      ValidRegime D j k g (branchIntercept D (moments D g) br s) s ∧
      ∀ b', ValidRegime D j k g b' s →
        crossingLoss D j k (branchIntercept D (moments D g) br s) s ≤ crossingLoss D j k b' s := by
  sorry

/- Proposition 6 -/
theorem branch_feasible (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I)
    (hw : ∀ i, 0 ≤ D.weight i) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s)
    (hp : PageCompatible D j k g) :
    (branchProblem D j k g br).Feasible s ↔
      ValidRegime D j k g (branchIntercept D (moments D g) br s) s := by
  sorry

/- Proposition 6 -/
theorem branch_metric_value (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s)
    (hg : ValidRegime D j k g (branchIntercept D (moments D g) br s) s) :
    (branchProblem D j k g br).value s =
      crossingLoss D j k (branchIntercept D (moments D g) br s) s := by
  sorry

/- Proposition 6 -/
theorem branch_degrees (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) :
    (branchNumerator D M br).natDegree ≤ 4 ∧
    (branchDenominator M br).natDegree ≤ 4 ∧
    (lowerPolynomial D M br t).natDegree ≤ 3 ∧
    (upperPolynomial D M br t).natDegree ≤ 3 := by
  sorry

/- Proposition 6 -/
theorem boundary_stationary_degree (D : Sample I K) (M : Moments) (t : I × Bool) :
    ((branchNumerator D M (.boundary t)).derivative * branchDenominator M (.boundary t) -
      branchNumerator D M (.boundary t) * (branchDenominator M (.boundary t)).derivative).natDegree ≤ 5 := by
  sorry

/- Proposition 6 -/
theorem stationary_degree (D : Sample I K) (M : Moments) (br : Branch I) :
    ((branchNumerator D M br).derivative * branchDenominator M br -
      branchNumerator D M br * (branchDenominator M br).derivative).natDegree ≤ 6 := by
  sorry

/- Theorem 7 -/
theorem rational_minimum_root (P : RationalProblem) (s : ℝ) (hs : P.Feasible s)
    (hd : P.denominator.eval s ≠ 0)
    (hmin : ∀ t, P.Feasible t → P.value s ≤ P.value t) :
    (∃ p ∈ P.guards, p ≠ 0 ∧ p.eval s = 0) ∨ P.stationary.eval s = 0 := by
  sorry

/- Theorem 7 -/
theorem rational_constant (P : RationalProblem) (hden : ∀ s, 0 < s → P.denominator.eval s ≠ 0)
    (hz : P.stationary = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : P.value s = P.value t := by
  sorry

/- Theorem 7 -/
theorem finite_candidate_coverage (P : RationalProblem)
    (hden : ∀ s, 0 < s → P.denominator.eval s ≠ 0)
    (s : ℝ) (hs : P.Feasible s) (hmin : ∀ t, P.Feasible t → P.value s ≤ P.value t) :
    ∃ t ∈ P.candidates, P.value t = P.value s := by
  sorry

/- Proposition 8 -/
theorem exceptional_minima (D : Sample I K) (j k : K) (hW : 0 < totalWeight D) :
    (0 ≤ bestHeight D j ∧ ∀ h, 0 ≤ h → horizontalLoss D j (bestHeight D j) ≤ horizontalLoss D j h) ∧
    (∀ b, verticalLoss D j k (bestIntercept D) ≤ verticalLoss D j k b) := by
  sorry

/- Theorem 9 -/
theorem crossing_candidate_coverage (D : Sample I K) (j k : K)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (b s : ℝ) (hs : 0 < s)
    (hmin : ∀ b' s', 0 < s' → crossingLoss D j k b s ≤ crossingLoss D j k b' s') :
    ∃ (g : I → Side) (br : Branch I) (t : ℝ),
      t ∈ (branchProblem D j k g br).candidates ∧ PageCompatible D j k g ∧
      crossingLoss D j k (branchIntercept D (moments D g) br t) t = crossingLoss D j k b s := by
  sorry

/- Theorem 9 -/
theorem candidate_valid [Fintype K] (D : Sample I K) (m : LineModel K) (hm : m ∈ candidateModels D) : m.Valid := by
  sorry

/- Theorem 9 -/
theorem finite_global_optimum [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (hW : 0 < totalWeight D) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m ∈ candidateModels D, m.Valid ∧ ∀ m', m'.Valid → m.loss D ≤ m'.loss D := by
  sorry

/- Theorem 9 -/
theorem zero_weight_loss (D : Sample I K) (hw : ∀ i, 0 ≤ D.weight i)
    (hW : totalWeight D = 0) (m : LineModel K) : m.loss D = 0 := by
  sorry

/- Corollary 10 -/
theorem finite_parameter_interval (t : I → ℝ) : ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ i, t i ∈ Set.Icc lo hi := by
  sorry

/- Corollary 10 -/
theorem finite_optimal_segment [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (hW : 0 < totalWeight D) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m ∈ candidateModels D, m.Valid ∧ ∃ j k, j ≠ k ∧ ∃ q : Frame I, UnitFrame q ∧
      ∃ lo hi : ℝ, lo ≤ hi ∧ (∀ i, q.2.2 i ∈ Set.Icc lo hi) ∧
      frameLoss D j k q = m.loss D ∧
      ∀ j' k' (q' : Frame I), j' ≠ k' → UnitFrame q' → frameLoss D j k q ≤ frameLoss D j' k' q' := by
  sorry

end BookPCAChallenge
end
