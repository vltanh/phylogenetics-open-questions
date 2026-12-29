import Mathlib

namespace DomainBoundaries

inductive State where
  | paired | query | target
  deriving DecidableEq

inductive Side where
  | before | after
  deriving DecidableEq

structure Grid where
  queryExtent : ℕ
  targetExtent : ℕ
  score : ℕ → ℕ → ℚ
  queryOpening : ℚ
  queryExtension : ℚ
  targetOpening : ℚ
  targetExtension : ℚ

def addOpt : Option ℚ → Option ℚ → Option ℚ
  | some a, some b => some (a + b)
  | _, _ => none

def maxOpt : Option ℚ → Option ℚ → Option ℚ
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a

def maxAll (values : List (Option ℚ)) : Option ℚ :=
  values.foldl maxOpt none

/-- Suffix recurrence in oriented displacement coordinates from the seed. -/
def recurrence (g : Grid) : ℕ → ℕ → ℕ → State → Option ℚ
  | 0, _, _, _ => none
  | fuel + 1, i, j, state =>
    match state with
    | .paired =>
      if i = 0 ∧ j = 0 then some 0
      else if 0 < i ∧ 0 < j then
        let diagonal := fun s => recurrence g fuel (i - 1) (j - 1) s
        addOpt (maxAll [diagonal .paired, diagonal .query, diagonal .target])
          (some (g.score i j))
      else none
    | .query =>
      if 0 < i then
        maxOpt
          (addOpt (recurrence g fuel (i - 1) j .paired) (some (-g.queryOpening)))
          (addOpt (recurrence g fuel (i - 1) j .query) (some (-g.queryExtension)))
      else none
    | .target =>
      if 0 < j then
        maxOpt
          (addOpt (recurrence g fuel i (j - 1) .paired) (some (-g.targetOpening)))
          (addOpt (recurrence g fuel i (j - 1) .target) (some (-g.targetExtension)))
      else none

def pairedScore (g : Grid) (i j : ℕ) : Option ℚ :=
  if i ≤ g.queryExtent ∧ j ≤ g.targetExtent then recurrence g (i + j + 1) i j .paired
  else none

def pathStep (g : Grid) (i j : ℕ) (previous move : State) :
    Option (ℕ × ℕ × ℚ) :=
  match move with
  | .paired =>
    if i < g.queryExtent ∧ j < g.targetExtent then some (i + 1, j + 1, g.score (i + 1) (j + 1))
    else none
  | .query =>
    if i < g.queryExtent ∧ previous ≠ .target then
      some (i + 1, j, - (if previous = .query then g.queryExtension else g.queryOpening))
    else none
  | .target =>
    if j < g.targetExtent ∧ previous ≠ .query then
      some (i, j + 1, - (if previous = .target then g.targetExtension else g.targetOpening))
    else none

def pathEval (g : Grid) : List State → ℕ → ℕ → State → ℚ →
    Option (ℕ × ℕ × State × ℚ)
  | [], i, j, state, value => some (i, j, state, value)
  | move :: more, i, j, previous, value =>
    (pathStep g i j previous move).bind fun (i', j', score) =>
      pathEval g more i' j' move (value + score)

def isMaximum (values : Set ℚ) (candidate : Option ℚ) : Prop :=
  match candidate with
  | none => ∀ value, value ∉ values
  | some value => IsGreatest values value

structure Sample (m : ℕ) where
  width : ℕ
  querySeed : Fin m
  targetSeed : Fin width
  score : Fin m → Fin width → ℚ
  queryOpening : ℚ
  queryExtension : ℚ
  targetOpening : ℚ
  targetExtension : ℚ
  weight : ℚ

def toCoordinate (side : Side) (anchor extent : ℕ) : ℕ :=
  match side with
  | .before => anchor - extent
  | .after => anchor + extent

def quadrant {m : ℕ} (s : Sample m) (side : Side) : Grid where
  queryExtent := if side = .before then s.querySeed.val else m - 1 - s.querySeed.val
  targetExtent := if side = .before then s.targetSeed.val else s.width - 1 - s.targetSeed.val
  score := fun i j =>
    let q := toCoordinate side s.querySeed.val i
    let t := toCoordinate side s.targetSeed.val j
    if hq : q < m then if ht : t < s.width then s.score ⟨q, hq⟩ ⟨t, ht⟩ else 0 else 0
  queryOpening := s.queryOpening
  queryExtension := s.queryExtension
  targetOpening := s.targetOpening
  targetExtension := s.targetExtension

def endValue {m : ℕ} (s : Sample m) (side : Side) (q : Fin m) (t : Fin s.width) :
    Option ℚ :=
  match side with
  | .before =>
    if q ≤ s.querySeed ∧ t ≤ s.targetSeed then
      pairedScore (quadrant s side) (s.querySeed.val - q.val) (s.targetSeed.val - t.val)
    else none
  | .after =>
    if s.querySeed ≤ q ∧ s.targetSeed ≤ t then
      pairedScore (quadrant s side) (q.val - s.querySeed.val) (t.val - s.targetSeed.val)
    else none

abbrev Group (m h : ℕ) := Fin h → Sample m

def bestTarget {m : ℕ} (s : Sample m) (side : Side) (q : Fin m) : Option ℚ :=
  maxAll ((List.finRange s.width).map (endValue s side q))

def aggregateSide {m h : ℕ} (g : Group m h) (side : Side) (q : Fin m) : Option ℚ :=
  ((List.finRange h).map (fun i => (bestTarget (g i) side q).map ((g i).weight * ·))).foldl
    addOpt (some 0)

def bestSide {m h : ℕ} (g : Group m h) (side : Side) : Option ℚ :=
  maxAll ((List.finRange m).map (aggregateSide g side))

def seedValue {m h : ℕ} (g : Group m h) : ℚ :=
  ∑ i, (g i).weight * (g i).score (g i).querySeed (g i).targetSeed

structure BoundaryChoice {m h : ℕ} (g : Group m h) where
  left : Fin m
  right : Fin m
  targetLeft : (i : Fin h) → Fin (g i).width
  targetRight : (i : Fin h) → Fin (g i).width

def tupleScore {m h : ℕ} (g : Group m h) (c : BoundaryChoice g) : Option ℚ :=
  if c.left ≤ c.right then
    ((List.finRange h).map (fun i =>
      (addOpt (endValue (g i) .before c.left (c.targetLeft i))
        (endValue (g i) .after c.right (c.targetRight i))).map ((g i).weight * ·))).foldl
      addOpt (some (seedValue g))
  else none

def optimum {m h : ℕ} (g : Group m h) : Option ℚ :=
  addOpt (some (seedValue g)) (addOpt (bestSide g .before) (bestSide g .after))

def sideOptimal {m h : ℕ} (g : Group m h) (side : Side) (q : Fin m)
    (targets : (i : Fin h) → Fin (g i).width) : Prop :=
  (∃ value, aggregateSide g side q = some value ∧ bestSide g side = some value) ∧
  ∀ i, endValue (g i) side q (targets i) = bestTarget (g i) side q

/-- Uniform changes of every oriented edge weight, with the same grid and states. -/
def gridPerturbation (g g' : Grid) (ε : ℚ) : Prop :=
  g.queryExtent = g'.queryExtent ∧ g.targetExtent = g'.targetExtent ∧
  (∀ i j, i ≤ g.queryExtent → j ≤ g.targetExtent → |g.score i j - g'.score i j| ≤ ε) ∧
  |g.queryOpening - g'.queryOpening| ≤ ε ∧ |g.queryExtension - g'.queryExtension| ≤ ε ∧
  |g.targetOpening - g'.targetOpening| ≤ ε ∧ |g.targetExtension - g'.targetExtension| ≤ ε

/-- The weighted uniform path-length bound for this orientation. -/
def sideBudget {m h : ℕ} (g : Group m h) (side : Side) (ε : Fin h → ℚ) : ℚ :=
  ∑ i, let grid := quadrant (g i) side
    (g i).weight * ((grid.queryExtent : ℚ) + (grid.targetExtent : ℚ)) * ε i

def tablePerturbation {m : ℕ} (f f' : Fin m → Option ℚ) (E : ℚ) : Prop :=
  ∀ j, (f j = none ∧ f' j = none) ∨
    ∃ a b, f j = some a ∧ f' j = some b ∧ |a - b| ≤ E

end DomainBoundaries

namespace DomainBoundariesChallenge

open DomainBoundaries

theorem oriented_recurrence_exact (g : Grid) (i j : ℕ) :
    isMaximum {s | ∃ path, pathEval g path 0 0 .paired 0 = some (i, j, .paired, s)}
      (pairedScore g i j) := by
  sorry

theorem common_boundary_optimum {m h : ℕ} (g : Group m h)
    (hPositive : 0 < h) (hWeights : ∀ i, 0 < (g i).weight) :
    isMaximum {value | ∃ c : BoundaryChoice g, tupleScore g c = some value} (optimum g) := by
  sorry

theorem boundary_ties_factor {m h : ℕ} (g : Group m h)
    (hPositive : 0 < h) (hWeights : ∀ i, 0 < (g i).weight) (c : BoundaryChoice g) :
    (∃ value, tupleScore g c = some value ∧ optimum g = some value) ↔
      sideOptimal g .before c.left c.targetLeft ∧ sideOptimal g .after c.right c.targetRight := by
  sorry

theorem oriented_error_bound (g g' : Grid) (ε : ℚ) (hε : 0 ≤ ε)
    (hEdge : gridPerturbation g g' ε) (i j : ℕ) :
    (pairedScore g i j = none ∧ pairedScore g' i j = none) ∨
      ∃ a b, pairedScore g i j = some a ∧ pairedScore g' i j = some b ∧
        |a - b| ≤ (↑i + ↑j) * ε := by
  sorry

theorem aggregate_error_bound {m h : ℕ} (g g' : Group m h) (side : Side) (ε : Fin h → ℚ)
    (hε : ∀ i, 0 ≤ ε i) (hWeights : ∀ i, 0 < (g i).weight ∧ (g i).weight = (g' i).weight)
    (hGrids : ∀ i s, gridPerturbation (quadrant (g i) s) (quadrant (g' i) s) (ε i)) :
    tablePerturbation (aggregateSide g side) (aggregateSide g' side) (sideBudget g side ε) := by
  sorry

theorem boundary_perturbation_band {m : ℕ} (f f' : Fin m → Option ℚ) (E : ℚ)
    (hE : 0 ≤ E) (hTable : tablePerturbation f f' E)
    (r : Fin m) (rValue : ℚ) (hScore : f' r = some rValue)
    (hOptimal : ∀ j v, f' j = some v → v ≤ rValue) :
    ∃ value, f r = some value ∧ ∀ j v, f j = some v → v - value ≤ 2 * E := by
  sorry

end DomainBoundariesChallenge
