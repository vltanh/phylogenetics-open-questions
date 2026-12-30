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

namespace GreedyAnomaly

def agree {X : Type*} (A B : Set X) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def hierarchy {X : Type*} (H : Finset (Set X)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, agree A B

def multiple {X : Type*} (A : Set X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b

def withinFibers {X Y : Type*} (f : Y → X) (K : Finset (Set Y)) : Prop :=
  ∀ B ∈ K, ∃ a, ∀ b ∈ B, f b = a

noncomputable def graft {X Y : Type*} (f : Y → X) (K : Finset (Set Y))
    (H : Finset (Set X)) : Finset (Set Y) := by
  classical
  exact K ∪ H.image (Set.preimage f)

end GreedyAnomaly

open scoped BigOperators
open GreedyAnomaly
noncomputable section
namespace GreedyAnomalyChallenge

set_option linter.unusedSectionVars false
set_option warningAsError false

section

theorem universe_counts : treeCodes.length = 105 ∧ splitMasks.length = 25 := by
  sorry

theorem universe_exact : treeCodes.Nodup ∧ splitMasks.Nodup ∧
    (∀ s ∈ splitMasks, 2 ≤ bitCount s ∧ bitCount s ≤ 4 ∧ s < 31) ∧
    (∀ t ∈ treeCodes, ((splitMasks.filter (fun s => t.testBit s)).length = 3)) := by
  sorry

theorem rooted_compatibility :
    compatible 24 30 = true ∧ compatible 24 6 = true ∧ compatible 30 6 = true ∧
    (∀ a ∈ splitMasks, ∀ b ∈ splitMasks,
      compatible a b = (a &&& b == 0 || a &&& b == a || a &&& b == b)) := by
  sorry

theorem different_compatible_output :
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode ∧ matchingCode ∈ treeCodes ∧ greedyCode ∈ treeCodes := by
  sorry

theorem rooted_probability_law :
    (rootedRows.map Prod.snd).sum = 1 ∧
    rootedRows.all (fun row => 0 < row.2) = true := by
  sorry

theorem rooted_exact :
    mass rootedRows rootedMatch = 3290224577 / 44789760000 ∧
    mass rootedRows rootedGreedy = 1552243937 / 22394880000 ∧
    splitMass rootedRows 6 - splitMass rootedRows 28 = 37824133 / 8957952000 ∧
    (∀ s ∈ splitMasks, s ≠ 24 → s ≠ 30 → s ≠ 6 →
      splitMass rootedRows s ≤ splitMass rootedRows 28) := by
  sorry

theorem rooted_margins : Margins rooted := by
  sorry

theorem msc_probability_law :
    (computedRows.map Prod.snd).sum = 1 ∧
    computedRows.all (fun row => 0 < row.2) = true := by
  sorry

theorem exact_comparison_data :
    mass computedRows matchingCode = 2217360672710225641 / 34332275390625000000 ∧
    mass computedRows greedyCode = 230018965748092281 / 3814697265625000000 ∧
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t ≤ mass computedRows greedyCode) ∧
    mass computedRows matchingCode - mass computedRows greedyCode =
      18398747622174389 / 4291534423828125000 ∧
    splitMass computedRows 12 - splitMass computedRows 7 =
      8824929383439570 / 1907348632812500000 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 →
        splitMass computedRows s ≤ splitMass computedRows 7) := by
  sorry

theorem six_taxon_counterexample :
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t + 1 / 250 < mass computedRows matchingCode) ∧
    (splitMass computedRows 3 + 1 / 250 < splitMass computedRows 15 ∧
      splitMass computedRows 12 + 1 / 250 < splitMass computedRows 3 ∧
      (∀ i : Fin 25, let s := splitMasks[i.val]!
        s ≠ 15 → s ≠ 3 → s ≠ 12 →
          splitMass computedRows s + 1 / 250 < splitMass computedRows 12)) ∧
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode := by
  sorry

theorem unrooted_margins : Margins unrooted := by
  sorry

theorem margin_survives {a b a' b' ε δ : ℝ}
    (gap : b + δ < a) (lower : a - ε ≤ a') (upper : b' ≤ b + ε)
    (radius : 2 * ε ≤ δ) : b' < a' := by
  sorry

theorem robust_mode (p : Nat → ℝ)
    (error : ∀ t, (mass computedRows t : ℝ) - 1 / 1000 ≤ p t ∧
      p t ≤ (mass computedRows t : ℝ) + 1 / 1000) :
    ∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → p t < p matchingCode := by
  sorry

theorem robust_split_order (q : Nat → ℝ)
    (error : ∀ s, (splitMass computedRows s : ℝ) - 1 / 1000 ≤ q s ∧
      q s ≤ (splitMass computedRows s : ℝ) + 1 / 1000) :
    q 3 < q 15 ∧ q 12 < q 3 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 → q s < q 12) := by
  sorry

theorem coordinate_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  sorry

theorem both_witnesses {w : Witness} (h : w = rooted ∨ w = unrooted)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  sorry

theorem total_variation_tie {X : Type*} (U : Finset X) (m r : X)
    (hm : m ∈ U) (hr : r ∈ U) (hne : m ≠ r)
    (p : X → ℝ) (hp : ∀ x ∈ U, 0 ≤ p x) (ht : ∑ x ∈ U, p x = 1)
    (δ : ℝ) (hd : 0 < δ) (he : p r + δ = p m) :
    ∃ p' : X → ℝ, (∀ x ∈ U, 0 ≤ p' x) ∧ ∑ x ∈ U, p' x = 1 ∧ p' r = p' m ∧
      p' r - p r = δ / 2 ∧
      ∀ A : Finset X, A ⊆ U → |(∑ x ∈ A, p' x) - ∑ x ∈ A, p x| ≤ δ / 2 := by
  sorry

theorem contamination_bound {p r ε : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) :
    p - ε ≤ (1 - ε) * p + ε * r ∧
    (1 - ε) * p + ε * r ≤ p + ε := by
  sorry

theorem mixture_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (1 - ε) * (w.gap : ℝ))
    (hm : ∀ i, (1 - ε) * ideal w i ≤ p i ∧ p i ≤ (1 - ε) * ideal w i + ε) :
    Priorities w p := by
  sorry

theorem contamination_stability {w : Witness} (hw : Margins w)
    {k : Nat} (r : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (w.gap : ℝ) / (1 + w.gap))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    Priorities w (fun i => mix ε (ideal w i) (r i)) := by
  sorry

theorem point_contamination_tie {w : Witness} (hw : Margins w)
    (ε : ℝ) (he : ε = (w.gap : ℝ) / (1 + w.gap)) :
    mix ε (mass w.law w.target) 0 = mix ε (mass w.law w.rival) 1 := by
  sorry

end

section

variable {X Y : Type*}

theorem graft_hierarchy (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hf : withinFibers f K) (hk : hierarchy K) (hh : hierarchy H) :
    hierarchy (graft f K H) := by
  sorry

theorem outside_fibers (f : Y → X) (K : Finset (Set Y))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∉ K := by
  sorry

theorem graft_feature (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∈ graft f K H ↔ A ∈ H := by
  sorry

theorem graft_injective (f : Y → X) (K : Finset (Set Y)) (H J : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) (hj : ∀ A ∈ J, multiple A)
    (he : graft f K H = graft f K J) : H = J := by
  sorry

theorem graft_size (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) :
    (graft f K H).card = K.card + H.card := by
  sorry

end

section

theorem weighted_budget {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (survive : ι → ℝ) (hs : ∀ i ∈ s, 0 ≤ survive i ∧ survive i ≤ 1)
    (h : ∀ i ∈ s, 1 - survive i ≤ weight i) :
    1 - ∏ i ∈ s, survive i ≤ ∑ i ∈ s, weight i := by
  sorry

theorem event_bounds {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1) (p a : ℝ)
    (ho : (∑ x, if ok x then mass x else 0) = a)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hs : (∑ x, if ok x then mass x * f x else 0) = a * p) :
    a * p ≤ ∑ x, mass x * f x ∧ (∑ x, mass x * f x) ≤ a * p + (1 - a) := by
  sorry

theorem expanded_law {w : Witness} (hw : Margins w)
    {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1)
    {k : Nat} (survival budget : Fin k → ℝ)
    (hb : ∀ i, 0 ≤ budget i) (hc : ∑ i, budget i ≤ 1 / 1000)
    (hd : ∀ i, 0 ≤ survival i ∧ survival i ≤ 1)
    (he : ∀ i, 1 - survival i ≤ budget i)
    (ho : (∑ x, if ok x then mass x else 0) = ∏ i, survival i)
    (f : Event k → Ω → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hs : ∀ i, (∑ x, if ok x then mass x * f i x else 0) =
      (∏ j, survival j) * ideal w i) :
    Priorities w (fun i => ∑ x, mass x * f i x) := by
  sorry

end

end GreedyAnomalyChallenge
