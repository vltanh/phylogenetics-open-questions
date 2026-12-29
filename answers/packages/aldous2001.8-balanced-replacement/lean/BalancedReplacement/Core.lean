import Mathlib

namespace BalancedReplacement

noncomputable section

open scoped BigOperators

inductive Replacement where
  | increase
  | decrease
  | marked
  | unmarked
  deriving DecidableEq

def nextCount (k : ℕ) : Replacement → ℕ
  | .increase => k + 1
  | .decrease => k - 1
  | _ => k

def possibleStep (n k : ℕ) : Replacement → Prop
  | .increase => 0 < k ∧ k < n
  | .decrease => 0 < k ∧ k < n
  | .marked => 2 ≤ k
  | .unmarked => k + 2 ≤ n

def feasible (n : ℕ) : ℕ → List Replacement → Prop
  | _, [] => True
  | k, event :: rest => possibleStep n k event ∧ feasible n (nextCount k event) rest

def scheduledCount (events : List Replacement) : ℕ :=
  events.foldl nextCount 1

abbrev Lineage := List Bool
abbrev MarkedState := List (Option Lineage)

def slot (state : MarkedState) (i : ℕ) : Option Lineage :=
  (state[i]?).getD none

def classOf (donor victim : Bool) : Replacement :=
  match donor, victim with
  | true, false => .increase
  | false, true => .decrease
  | true, true => .marked
  | false, false => .unmarked

def eligible (state : MarkedState) (event : Replacement) : Finset (ℕ × ℕ) :=
  ((Finset.range state.length).product (Finset.range state.length)).filter fun (u, v) =>
    u ≠ v ∧ classOf (slot state u).isSome (slot state v).isSome = event

def updateState (state : MarkedState) (u v : ℕ) : MarkedState :=
  match slot state u with
  | none => state.set v none
  | some path => (state.set u (some (path ++ [false]))).set v (some (path ++ [true]))

def initialState (n : ℕ) : MarkedState :=
  some [] :: List.replicate (n - 1) none

def expand (states : List (MarkedState × ℚ)) (event : Replacement) :
    List (MarkedState × ℚ) :=
  states.flatMap fun (state, mass) =>
    let pairs := eligible state event
    pairs.toList.map fun (u, v) => (updateState state u v, mass / (pairs.card : ℚ))

def shapeCode : ℕ → List Lineage → String
  | 0, _ => "L"
  | fuel + 1, paths =>
    if paths.length ≤ 1 then "L"
    else
      let left := (paths.filter fun path => path.head? == some false).map List.tail
      let right := (paths.filter fun path => path.head? == some true).map List.tail
      if left.isEmpty then shapeCode fuel right
      else if right.isEmpty then shapeCode fuel left
      else
        let l := shapeCode fuel left
        let r := shapeCode fuel right
        if l ≤ r then "(" ++ l ++ r ++ ")" else "(" ++ r ++ l ++ ")"

def observedShape (paths : List Lineage) : String :=
  shapeCode (paths.foldl (fun fuel path => max fuel path.length) 0) paths

def scheduledShapeMass (n : ℕ) (events : List Replacement) (shape : String) : ℚ :=
  let states := events.foldl expand [(initialState n, 1)]
  (states.map fun (state, mass) =>
    if observedShape (state.filterMap id) = shape then mass else 0).sum

def yuleAdvance (states : List (List Lineage × ℚ)) :
    List (List Lineage × ℚ) :=
  states.flatMap fun (paths, mass) =>
    (List.range paths.length).filterMap fun i =>
      match paths[i]? with
      | none => none
      | some path =>
        some ((paths.set i (path ++ [false])) ++ [path ++ [true]], mass / (paths.length : ℚ))

def yuleShapeMass (n : ℕ) (shape : String) : ℚ :=
  let states := (List.range (n - 1)).foldl (fun acc _ => yuleAdvance acc) [([[]], 1)]
  (states.map fun (paths, mass) => if observedShape paths = shape then mass else 0).sum

def transitions (path : List ℕ) : List (ℕ × ℕ) := path.zip (path.drop 1)

def fixingPath (n : ℕ) (path : List ℕ) : Prop :=
  path.head? = some 1 ∧ path.getLast? = some n ∧
  ∀ step ∈ transitions path,
    (0 < step.1 ∧ step.1 < n) ∧ (step.2 = step.1 + 1 ∨ step.1 = step.2 + 1)

def downwardVector (n : ℕ) (path : List ℕ) : List ℕ :=
  (List.range (n - 2)).map fun j =>
    ((transitions path).filter (fun pair => pair == (j + 2, j + 1))).length

def walkWeight (up : ℕ → ℝ) (path : List ℕ) : ℝ :=
  ((transitions path).map fun (prior, next) =>
    if prior < next then up prior else 1 - up prior).prod

def weightedFixingPath (n : ℕ) (up : ℕ → ℝ) (path : List ℕ) : ℝ := by
  classical
  exact if fixingPath n path then walkWeight up path else 0

def fixFromOne (n : ℕ) (up : ℕ → ℝ) : ℝ :=
  ∑' path : List ℕ, weightedFixingPath n up path

def conditionalPathMass (n : ℕ) (up : ℕ → ℝ) (path : List ℕ) : ℝ :=
  weightedFixingPath n up path / fixFromOne n up

def conditionalVectorMass (n : ℕ) (up : ℕ → ℝ) (counts : List ℕ) : ℝ :=
  ∑' path : List ℕ, if downwardVector n path = counts then conditionalPathMass n up path else 0

def adjacentProduct (up : ℕ → ℝ) (j : ℕ) : ℝ := up j * (1 - up (j + 1))

def upValid (n : ℕ) (up : ℕ → ℝ) : Prop :=
  ∀ k, 0 < k → k < n → 0 < up k ∧ up k < 1

def stepCount (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = n then 1 else 0
  | remaining + 1, k =>
    if 0 < k ∧ k < n then stepCount n remaining (k + 1) + stepCount n remaining (k - 1) else 0

def fixingCount (n d : ℕ) : ℕ := stepCount n (n - 1 + 2 * d) 1

def fitnessUp (fitness : ℝ) : ℝ := fitness / (1 + fitness)

def constantFixation (n : ℕ) (p : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / (n : ℝ)
  else let τ := (1 - p) / p
       (1 - τ) / (1 - τ ^ n)

def fitnessTail (n : ℕ) (r : ℝ) (d : ℕ) : ℝ :=
  let p := fitnessUp r
  ((p ^ (n - 1)) * ∑ j ∈ Finset.range (d + 1),
    (fixingCount n j : ℝ) * (p * (1 - p)) ^ j) / constantFixation n p

def h (c : ℝ) (k : ℕ) : ℝ := (k : ℝ) + c

def tiltedUp (c : ℝ) (k : ℕ) : ℝ := h c (k + 1) / (2 * h c k)

def pairMultiplier (c : ℝ) (before after : ℕ) : ℝ :=
  h c after / h c before

def neutralHazard (n : ℕ) (β : ℝ) : ℝ :=
  (n : ℝ) * ((n - 1 : ℕ) : ℝ) * β

def tiltedHazard (n k : ℕ) (β c : ℝ) : ℝ :=
  let marked := (k : ℝ)
  let resident := ((n - k : ℕ) : ℝ)
  β * (marked * (marked - 1) + resident * (resident - 1) +
    marked * resident * (pairMultiplier c k (k + 1) + pairMultiplier c k (k - 1)))

structure TimedEvent where
  before : ℕ
  after : ℕ
  donor : ℕ
  victim : ℕ
  wait : ℝ

def initialTypes (n : ℕ) : List Bool := true :: List.replicate (n - 1) false

def markedCount (types : List Bool) : ℕ := (types.filter id).length

def connectedTiming (n : ℕ) : List Bool → List TimedEvent → Prop
  | types, [] => markedCount types = n
  | types, event :: rest =>
    let k := markedCount types
    let next := types.set event.victim ((types[event.donor]?).getD false)
    types.length = n ∧ 0 < k ∧ k < n ∧ event.before = k ∧
    event.donor < n ∧ event.victim < n ∧ event.donor ≠ event.victim ∧
    event.after = markedCount next ∧ 0 ≤ event.wait ∧ connectedTiming n next rest

def neutralDensity (n : ℕ) (β : ℝ) (events : List TimedEvent) : ℝ :=
  (events.map fun event => β * Real.exp (-neutralHazard n β * event.wait)).prod

def tiltedDensity (n : ℕ) (β c : ℝ) (events : List TimedEvent) : ℝ :=
  (events.map fun event =>
    β * pairMultiplier c event.before event.after *
      Real.exp (-tiltedHazard n event.before β c * event.wait)).prod

end

end BalancedReplacement
