import Mathlib

noncomputable section

set_option autoImplicit false

namespace NineFacetsChallenge

open scoped BigOperators

abbrev Point := Fin 3 → ℝ
abbrev LayerPoint := Fin 2 → ℝ

inductive Move where
  | diagonal
  | horizontal
  | vertical
  deriving DecidableEq

structure Instance where
  m : ℕ
  n : ℕ
  marked : ℕ

def Valid (p : Instance) : Prop :=
  1 ≤ p.marked ∧ p.marked ≤ p.m ∧ 1 ≤ p.n

def before (p : Instance) : ℕ := p.marked - 1
def after (p : Instance) : ℕ := p.m - p.marked

structure Counts where
  consumedFirst : ℕ
  consumedSecond : ℕ
  mismatches : ℕ
  diagonals : ℕ
  gaps : ℕ
  previous : Move

def advance (marked : ℕ) (state : Counts) (move : Move) : Counts :=
  match move with
  | .diagonal =>
      { state with
        consumedFirst := state.consumedFirst + 1
        consumedSecond := state.consumedSecond + 1
        mismatches := state.mismatches + if state.consumedFirst + 1 = marked then 1 else 0
        diagonals := state.diagonals + 1
        previous := .diagonal }
  | .horizontal =>
      { state with
        consumedFirst := state.consumedFirst + 1
        gaps := state.gaps + if state.previous = .horizontal then 0 else 1
        previous := .horizontal }
  | .vertical =>
      { state with
        consumedSecond := state.consumedSecond + 1
        gaps := state.gaps + if state.previous = .vertical then 0 else 1
        previous := .vertical }

def counts (p : Instance) (path : List Move) : Counts :=
  path.foldl (advance p.marked) ⟨0, 0, 0, 0, 0, .diagonal⟩

def complete (p : Instance) (path : List Move) : Prop :=
  (counts p path).consumedFirst = p.m ∧ (counts p path).consumedSecond = p.n

def x (markPaired : Bool) : ℕ := if markPaired then 1 else 0

def diagMin (paired : Bool) : ℕ := if paired then 1 else 0

def diagMax (p : Instance) (paired : Bool) : ℕ :=
  min (if paired then p.m else p.m - 1) p.n

def feasible (p : Instance) (paired : Bool) (diagonal : ℕ) : Prop :=
  diagMin paired ≤ diagonal ∧ diagonal ≤ diagMax p paired

def witness (p : Instance) (paired : Bool) (d : ℕ) (path : List Move) : Prop :=
  complete p path ∧ (counts p path).mismatches = x paired ∧ (counts p path).diagonals = d

def minimum (p : Instance) (paired : Bool) (d : ℕ) : ℕ :=
  (if d < p.m then 1 else 0) + (if d < p.n then 1 else 0) +
  (if paired = true ∧ max (before p) (after p) < p.m - d then 1 else 0)

def aIntercept (p : Instance) (paired : Bool) : ℕ :=
  if paired then (before p + 1) / 2 + (after p + 1) / 2
  else 1 + before p / 2 + after p / 2

def cIntercept (p : Instance) (paired : Bool) : ℤ :=
  if paired then (if 0 < before p then 1 else 0) + (if 0 < after p then 1 else 0) - 1
  else 1

def upperA (p : Instance) (paired : Bool) : ℤ :=
  min ((p.m : ℤ) + p.n) ((aIntercept p paired : ℤ) + 2 * p.n)

def upperB (p : Instance) (paired : Bool) : ℤ :=
  min (2 * (p.m : ℤ) + 1) (2 * (p.n : ℤ) + cIntercept p paired)

def maximum (p : Instance) (paired : Bool) (d : ℕ) : ℤ :=
  min (upperA p paired - 2 * (d : ℤ)) (upperB p paired - (d : ℤ))

def coordinates (u v w : ℝ) : Point := fun i => if i = 0 then u else if i = 1 then v else w

def summary (p : Instance) (path : List Move) : Point :=
  let state := counts p path
  coordinates state.mismatches state.diagonals state.gaps

def alignmentPolytope (p : Instance) : Set Point :=
  convexHull ℝ {y | ∃ path, complete p path ∧ summary p path = y}

def isLowCandidate (p : Instance) (paired : Bool) (d : ℕ) : Prop :=
  d = diagMin paired ∨ d = diagMax p paired ∨
    (paired = true ∧ d = min (before p) (after p) + 1)

def isHighCandidate (p : Instance) (paired : Bool) (d : ℕ) : Prop :=
  d = diagMin paired ∨ d = diagMax p paired ∨
    (d : ℤ) = upperA p paired - upperB p paired

def candidates (p : Instance) : Set Point :=
  {u | ∃ (paired : Bool) (d : ℕ), feasible p paired d ∧
    ((isLowCandidate p paired d ∧ u = coordinates (x paired) d (minimum p paired d)) ∨
     (isHighCandidate p paired d ∧ u = coordinates (x paired) d (maximum p paired d)))}

def dot (a b : Point) : ℝ := ∑ j, a j * b j
def layerDot (a b : LayerPoint) : ℝ := ∑ j, a j * b j

def layer (coordinate : ℝ) (u : LayerPoint) : Point := coordinates coordinate (u 0) (u 1)

def exposed (P : Set Point) (direction : Point) : Set Point :=
  {u | u ∈ P ∧ ∀ v ∈ P, dot direction v ≤ dot direction u}

def affineDim (P : Set Point) : ℕ := Module.finrank ℝ (vectorSpan ℝ P)

def relativeFacet (P F : Set Point) : Prop :=
  (∃ direction, F = exposed P direction) ∧ F.Nonempty ∧ affineDim F + 1 = affineDim P

def extreme (P : Set Point) (u : Point) : Prop :=
  u ∈ P ∧ ∀ a ∈ P, ∀ b ∈ P, (1 / 2 : ℝ) • (a + b) = u → a = b

def sharpInstance (m : ℕ) : Instance := ⟨m, m + 3, 2⟩

def sharpInequalities (m : ℕ) (p : Point) : Prop :=
  let x := p 0
  let d := p 1
  let g := p 2
  0 ≤ x ∧ x ≤ 1 ∧ x ≤ d ∧ d ≤ (m : ℝ) - 1 + x ∧
    d + g ≤ 2 * (m : ℝ) + 1 ∧ 2*d + g ≤ 2 * (m : ℝ) + 3 ∧
    2 ≤ g + x ∧ 2 + 2*x ≤ d + g ∧ 2*(m : ℝ) - 4 + 2*x ≤ d + ((m : ℝ) - 2)*g


/-- The lower gap-run envelope on an attainable diagonal-count layer. -/
theorem attainableMinimum (p : Instance) (hp : Valid p) (paired : Bool) (d : ℕ)
    (hf : feasible p paired d) :
    (∀ path, witness p paired d path → minimum p paired d ≤ (counts p path).gaps) ∧
    (∃ path, witness p paired d path ∧ minimum p paired d = (counts p path).gaps) := by
  sorry

/-- The two upper lines give a sharp gap-run maximum for every feasible count. -/
theorem attainableMaximum (p : Instance) (hp : Valid p) (paired : Bool) (d : ℕ)
    (hf : feasible p paired d) :
    (∀ path, witness p paired d path → ((counts p path).gaps : ℤ) ≤ maximum p paired d) ∧
    (∃ path, witness p paired d path ∧ ((counts p path).gaps : ℤ) = maximum p paired d) := by
  sorry

/-- Endpoints and the two possible breakpoints generate the full hull. -/
theorem constantCandidateHull (p : Instance) (hp : Valid p) :
    alignmentPolytope p = convexHull ℝ (candidates p) := by
  sorry

/-- Tying the support values of both layers exposes exactly their tied local faces. -/
theorem tiedLayers (Q0 Q1 : Set LayerPoint) (w : LayerPoint) (h0 h1 : ℝ)
    (hu0 : ∀ u ∈ Q0, layerDot w u ≤ h0) (hu1 : ∀ u ∈ Q1, layerDot w u ≤ h1)
    (he0 : ∃ u ∈ Q0, layerDot w u = h0) (he1 : ∃ u ∈ Q1, layerDot w u = h1) :
    exposed (convexHull ℝ ((layer 0 '' Q0) ∪ (layer 1 '' Q1)))
      (coordinates (h0 - h1) (w 0) (w 1)) =
    convexHull ℝ ((layer 0 '' {u ∈ Q0 | layerDot w u = h0}) ∪
      (layer 1 '' {u ∈ Q1 | layerDot w u = h1})) := by
  sorry

/-- The one-exception hull has at most eleven vertices and nine intrinsic facets. -/
theorem uniformCounts (p : Instance) (hp : Valid p) :
    ∃ (vertices : Finset Point) (facets : Finset (Set Point)),
      vertices.card ≤ 11 ∧ facets.card ≤ 9 ∧
      (∀ u, u ∈ vertices ↔ extreme (alignmentPolytope p) u) ∧
      (∀ F, F ∈ facets ↔ relativeFacet (alignmentPolytope p) F) := by
  sorry

/-- The infinite sharp witnesses have exactly the displayed halfspace intersection. -/
theorem sharpFamilyInequalities (m : ℕ) (hm : 4 ≤ m) :
    alignmentPolytope (sharpInstance m) = {p | sharpInequalities m p} := by
  sorry

/-- Every member of the sharp family realizes both cardinality bounds in dimension three. -/
theorem sharpFamilyCounts (m : ℕ) (hm : 4 ≤ m) :
    let P := alignmentPolytope (sharpInstance m)
    affineDim P = 3 ∧
    ∃ (vertices : Finset Point) (facets : Finset (Set Point)),
      vertices.card = 11 ∧ facets.card = 9 ∧
      (∀ u, u ∈ vertices ↔ extreme P u) ∧
      (∀ F, F ∈ facets ↔ relativeFacet P F) := by
  sorry

end NineFacetsChallenge
