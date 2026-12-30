module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

namespace GreedyAnomaly

structure State where
  lines : List Nat
  clades : List Nat
  weight : ℚ
  deriving Inhabited, Repr

def merges : List Nat → List (Nat × List Nat)
  | [] => []
  | h :: tail =>
      (tail.zipIdx.map fun (j, i) => (h ||| j, (h ||| j) :: tail.eraseIdx i)) ++
      ((merges tail).map fun (m, rest) => (m, h :: rest))

/-- All specified sequences of exactly k pair mergers, each counted once. -/
def paths : Nat → List Nat → List Nat → List (List Nat × List Nat)
  | 0, lines, gene => [(lines, gene)]
  | k + 1, lines, gene =>
      (merges lines).flatMap fun (m, after) => paths k after (m :: gene)

def rate (k : Nat) : ℚ := ((k * (k - 1) / 2 : Nat) : ℚ)

/-- The classical pure-death probability of one specified ordered merger
sequence, with a starting and b surviving lineages, x = exp(-t). -/
def sequenceProbability (a b : Nat) (x : ℚ) : ℚ :=
  let ks := (List.range (a + 1)).filter fun k => b ≤ k
  (ks.map fun k =>
    x ^ (k * (k - 1) / 2) /
      (((ks.filter fun j => j != k).map fun j => rate j - rate k).prod)).sum

def population (x : ℚ) (input : List State) : List State :=
  input.flatMap fun s =>
    (List.range s.lines.length).flatMap fun k =>
      (paths k s.lines s.clades).map fun (lines, clades) =>
        ⟨lines, clades, s.weight * sequenceProbability s.lines.length (s.lines.length - k) x⟩

def addLeaf (leaf : Nat) (input : List State) : List State :=
  input.map fun s => { s with lines := leaf :: s.lines }

def rootSequenceProbability (a : Nat) : ℚ :=
  1 / (((List.range (a + 1)).filter fun k => 2 ≤ k).map rate).prod

def completeAtRoot (input : List State) : List State :=
  input.flatMap fun s =>
    (paths (s.lines.length - 1) s.lines s.clades).map fun (lines, clades) =>
      ⟨lines, clades, s.weight * rootSequenceProbability s.lines.length⟩

def bitCount (s : Nat) : Nat := ((List.range 6).filter s.testBit).length

def nontrivial (s : Nat) : Bool := 2 ≤ bitCount s && bitCount s ≤ 4

def codeOfClades (clades : List Nat) : Nat :=
  clades.foldl (fun code c =>
    if nontrivial c then code ||| (1 <<< min c (63 ^^^ c)) else code) 0

def splitMasks : List Nat :=
  (List.range 32).filter fun s => nontrivial s && s < (63 ^^^ s)

def compatible (a b : Nat) : Bool :=
  (a &&& b == 0) || (a &&& (63 ^^^ b) == 0) ||
    ((63 ^^^ a) &&& b == 0) || ((63 ^^^ a) &&& (63 ^^^ b) == 0)

/-- All maximal compatible triples of nontrivial splits of six taxa. -/
def treeCodes : List Nat :=
  splitMasks.flatMap fun a => splitMasks.flatMap fun b => splitMasks.filterMap fun c =>
    if a < b && b < c && compatible a b && compatible a c && compatible b c
    then some ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) else none

def matchingCode : Nat := (1 <<< 3) ||| (1 <<< 7) ||| (1 <<< 15)
def greedyCode : Nat := (1 <<< 15) ||| (1 <<< 3) ||| (1 <<< 12)

/-- Species tree (a,(b,(c,(d,(e,f))))). Internal populations, from the
cherry upwards, have survival probabilities 1/2, 24/25, 4/5, 19/20. -/
def completedStates : List State :=
  let s₀ : List State := [⟨[16, 32], [], 1⟩]
  let s₁ := addLeaf 8 (population (1 / 2) s₀)
  let s₂ := addLeaf 4 (population (24 / 25) s₁)
  let s₃ := addLeaf 2 (population (4 / 5) s₂)
  let s₄ := addLeaf 1 (population (19 / 20) s₃)
  completeAtRoot s₄

abbrev Law := List (Nat × ℚ)

def computedRows : Law :=
  treeCodes.map fun t => (t, (completedStates.map fun s =>
    if codeOfClades s.clades == t then s.weight else 0).sum)

def mass (law : Law) (t : Nat) : ℚ :=
  (law.map fun row => if row.1 == t then row.2 else 0).sum

def splitMass (law : Law) (s : Nat) : ℚ :=
  (law.map fun row => if row.1.testBit s then row.2 else 0).sum

/-- Rooted five-leaf caterpillar, with masks below 32.
The full mask 31 is ignored when recording proper clades. -/
def rootedStates : List State :=
  let s₀ : List State := [⟨[8, 16], [], 1⟩]
  let s₁ := addLeaf 4 (population (4 / 9) s₀)
  let s₂ := addLeaf 2 (population (29 / 30) s₁)
  let s₃ := addLeaf 1 (population (3 / 4) s₂)
  completeAtRoot s₃

def rootedRows : Law :=
  treeCodes.map fun t => (t, (rootedStates.map fun s =>
    if codeOfClades s.clades == t then s.weight else 0).sum)

def rootedMatch : Nat := (1 <<< 24) ||| (1 <<< 28) ||| (1 <<< 30)
def rootedGreedy : Nat := (1 <<< 6) ||| (1 <<< 24) ||| (1 <<< 30)

def rootedGap : ℚ := 185736703 / 44789760000
def unrootedGap : ℚ := 18398747622174389 / 4291534423828125000

/-- The target topology, its nearest rival and the greedy features in order. -/
structure Witness where
  target : Nat
  rival : Nat
  first : Nat
  second : Nat
  third : Nat
  gap : ℚ
  law : Law

def rooted : Witness := ⟨rootedMatch, rootedGreedy, 24, 30, 6, rootedGap, rootedRows⟩

def unrooted : Witness := ⟨matchingCode, greedyCode, 15, 3, 12, unrootedGap, computedRows⟩

/-- A positive lower bound on mode and greedy comparisons, attained by the rival.
The endpoint inequalities compare supported events with forced and absent ones. -/
def Margins (w : Witness) : Prop :=
  let p := mass w.law
  let q := splitMass w.law
  1 / 250 < w.gap ∧ p w.rival + w.gap = p w.target ∧
  w.target ≠ w.rival ∧ w.target ∈ treeCodes ∧ w.rival ∈ treeCodes ∧
  (∀ t ∈ treeCodes, t ≠ w.target → p t + w.gap ≤ p w.target) ∧
  q w.second + w.gap ≤ q w.first ∧ q w.third + w.gap ≤ q w.second ∧
  (∀ s ∈ splitMasks, s ≠ w.first → s ≠ w.second → s ≠ w.third →
     q s + w.gap ≤ q w.third) ∧
  w.gap ≤ p w.target ∧ w.gap ≤ q w.third ∧ q w.first + w.gap ≤ 1

/-- Index events on a deterministic expansion and deviations from that expansion. -/
inductive Event (k : Nat)
  | tree (t : Nat)
  | broken (t : Nat)
  | feature (s : Nat)
  | forced (i : Fin k)
  | other (s : Nat)

noncomputable def ideal (w : Witness) {k : Nat} : Event k → ℝ
  | .tree t => mass w.law t
  | .broken _ => 0
  | .feature s => splitMass w.law s
  | .forced _ => 1
  | .other _ => 0

/-- The matching topology beats every competing topology.
Forced features precede the greedy ones, which beat every remaining feature. -/
def Priorities (w : Witness) {k : Nat} (p : Event k → ℝ) : Prop :=
  (∀ t ∈ treeCodes, t ≠ w.target → p (.tree t) < p (.tree w.target)) ∧
  (∀ t, p (.broken t) < p (.tree w.target)) ∧
  (∀ i, p (.feature w.first) < p (.forced i)) ∧
  p (.feature w.second) < p (.feature w.first) ∧
  p (.feature w.third) < p (.feature w.second) ∧
  (∀ s ∈ splitMasks, s ≠ w.first → s ≠ w.second → s ≠ w.third →
    p (.feature s) < p (.feature w.third)) ∧
  (∀ s, p (.other s) < p (.feature w.third))

noncomputable def mix (ε p r : ℝ) : ℝ := (1 - ε) * p + ε * r

end GreedyAnomaly
