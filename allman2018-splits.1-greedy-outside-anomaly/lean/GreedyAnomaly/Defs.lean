import Mathlib

/-! Definitions for an exact unrooted six-taxon multispecies-coalescent certificate.
A lineage is a leaf bitmask; a gene topology is encoded by its nontrivial splits.
Every ordered pair-merger sequence is enumerated. No probability table is an input
of `computedRows`. Rational survival x represents the branch length -log x. -/

-- BEGIN SHARED DEFINITIONS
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

end GreedyAnomaly
-- END SHARED DEFINITIONS
