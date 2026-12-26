import Mathlib

/-! Explicit four-lineage history integrals. No score ordering is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapse

abbrev Weight := ℝ → ℝ≥0∞

inductive GeneTree where
  | leaf : Nat → GeneTree
  | fork : GeneTree → GeneTree → GeneTree
deriving DecidableEq

def GeneTree.leaves : GeneTree → Finset Nat
  | .leaf a => {a}
  | .fork l r => l.leaves ∪ r.leaves

def GeneTree.hasClade (s : Finset Nat) : GeneTree → Bool
  | .leaf a => decide ({a} = s)
  | .fork l r => decide (l.leaves ∪ r.leaves = s) || l.hasClade s || r.hasClade s

def GeneTree.quartet (g : GeneTree) : Fin 3 :=
  if g.hasClade {0, 1} || g.hasClade {2, 3} then 0
  else if g.hasClade {0, 2} || g.hasClade {1, 3} then 1 else 2

def fourLabels (p : Fin 6) : Nat × Nat × Nat × Nat :=
  match p.val with
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 2, 1, 3)
  | 2 => (0, 3, 1, 2)
  | 3 => (1, 2, 0, 3)
  | 4 => (1, 3, 0, 2)
  | _ => (2, 3, 0, 1)

/-- First pair `p`; second pair 0 joins its complement, 1/2 joins one remaining leaf. -/
def geneHistory (p : Fin 6) (j : Fin 3) : GeneTree :=
  let (a,b,c,d) := fourLabels p
  let cherry := GeneTree.fork (.leaf a) (.leaf b)
  if j = 0 then .fork cherry (.fork (.leaf c) (.leaf d))
  else if j = 1 then .fork (.fork cherry (.leaf c)) (.leaf d)
  else .fork (.fork cherry (.leaf d)) (.leaf c)

def pairTopology (p : Fin 6) : Fin 3 :=
  match p.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 0

def abcPair (p : Fin 3) : Fin 6 :=
  match p.val with | 0 => 0 | 1 => 1 | _ => 3

def survival (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-r * t))

def avg (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, h x ∂ProbabilityTheory.expMeasure r

def initialAvg (t : ℝ) (h : Weight) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 t, h x ∂ProbabilityTheory.expMeasure 1

/-- Root waiting time for three lineages; the extra root wait is needed for a balanced genealogy. -/
def rootChoice (j : Fin 3) (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  if j = 0 then avg 3 (fun x => avg 1 (fun z => h (r + x + 2*z)))
  else avg 3 (fun x => h (r + x))

def rootContinuation (r : ℝ) (h : Weight) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * ∑ j : Fin 3, rootChoice j r h

/-- Eighteen actual ranked coalescent histories after four lineages enter the root. -/
def rootScore (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  (1/18 : ℝ≥0∞) * ∑ p : Fin 6, ∑ j : Fin 3,
    if (geneHistory p j).quartet = q then rootChoice j 0 h else 0

/-- Uniform first pair among the three lineages a,b,c. -/
def abcAverage (q : Fin 3) (v : ℝ≥0∞) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * ∑ p : Fin 3, if pairTopology (abcPair p) = q then v else 0

def afterFirst (t r : ℝ) (h : Weight) : ℝ≥0∞ :=
  initialAvg t (fun y => h (r+y)) + survival 1 t * rootContinuation (r+t) h

/-- Three-lineage epoch of length t, conditioned on no earlier a,b coalescence. -/
def caterpillarBackground (t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 3 t * rootScore q h +
  (∫⁻ x in Ioo 0 t, abcAverage q (afterFirst (t-x) 0 h)
    ∂ProbabilityTheory.expMeasure 3)

def caterpillarEarly (s t : ℝ) (h : Weight) : ℝ≥0∞ :=
  initialAvg s (fun u => afterFirst t (s-u) h)

def caterpillarScore (s t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 1 s * caterpillarBackground t q h +
  if q = 0 then caterpillarEarly s t h else 0

def balancedEarly (s t : ℝ) (h : Weight) : ℝ≥0∞ :=
  survival 1 t * initialAvg s (fun u => rootContinuation (s-u) h) +
  survival 1 s * initialAvg t (fun v => rootContinuation (t-v) h) +
  initialAvg s (fun u => initialAvg t (fun v =>
    avg 1 (fun z => h (s+t-u-v+2*z))))

def balancedScore (s t : ℝ) (q : Fin 3) (h : Weight) : ℝ≥0∞ :=
  survival 1 (s+t) * rootScore q h +
  if q = 0 then balancedEarly s t h else 0

def thresholdWeight (τ : ℝ) : Weight := fun l => if τ ≤ l then 1 else 0
def poissonWeight (rate : ℝ) : Weight := fun l => ENNReal.ofReal (1 - Real.exp (-rate*l))

def tailPositive (h : Weight) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ η : ℝ≥0∞, 0 < η ∧ ∀ l : ℝ, K ≤ l → η ≤ h l

def rootWitness (K : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ :=
  (1/3 : ℝ≥0∞) * (η * ProbabilityTheory.expMeasure 1 (Ioo (K+1) (K+2))) *
    ProbabilityTheory.expMeasure 3 (Ioo 0 1)

def collapseProbability (rate l : ℝ) : ℝ := Real.exp (-rate*l)
def pathUnresolved (c : ℝ → ℝ) (ls : List ℝ) : ℝ := (ls.map c).prod
def subdivisionCompatible (c : ℝ → ℝ) : Prop :=
  ∀ ls : List ℝ, (∀ l ∈ ls, 0 ≤ l) → pathUnresolved c ls = c ls.sum

/-! A finite full-genealogy skeleton. `none` is an auxiliary-only carrier;
`some i` is the carrier of focal taxon i. Edge lengths are full edges, not
the total length of the induced quartet path. -/
inductive CarrierTree where
  | tip : Option (Fin 4) → CarrierTree
  | join : ℝ → CarrierTree → ℝ → CarrierTree → CarrierTree

def CarrierTree.focalCount : CarrierTree → Nat
  | .tip none => 0
  | .tip (some _) => 1
  | .join _ l _ r => l.focalCount + r.focalCount

def CarrierTree.focalSet : CarrierTree → Finset (Fin 4)
  | .tip none => ∅
  | .tip (some a) => {a}
  | .join _ l _ r => l.focalSet ∪ r.focalSet

def CarrierTree.rename (p : Equiv.Perm (Fin 4)) : CarrierTree → CarrierTree
  | .tip a => .tip (a.map p)
  | .join x l y r => .join x (l.rename p) y (r.rename p)

def CarrierTree.cluster (s : Finset (Fin 4)) : CarrierTree → Prop
  | .tip a => (CarrierTree.tip a).focalSet = s
  | .join x l y r => (CarrierTree.join x l y r).focalSet = s ∨ l.cluster s ∨ r.cluster s

def CarrierTree.displays (t : CarrierTree) (a b c d : Fin 4) : Prop :=
  t.cluster {a,b} ∨ t.cluster {c,d}

/-- All rooted edges carrying exactly two focal descendants. -/
def CarrierTree.innerEdges : CarrierTree → List ℝ
  | .tip _ => []
  | .join x l y r =>
      (if l.focalCount = 2 then [x] else []) ++ l.innerEdges ++
      (if r.focalCount = 2 then [y] else []) ++ r.innerEdges

/-- Suppress the actual full-genealogy root: when it splits 2+2, its two
incident edges become one full unrooted edge of summed length. -/
def CarrierTree.pathEdges : CarrierTree → List ℝ
  | .tip _ => []
  | .join x l y r =>
      if l.focalCount = 2 ∧ r.focalCount = 2 then
        l.innerEdges ++ r.innerEdges ++ [x+y]
      else (CarrierTree.join x l y r).innerEdges

/-- Replace a focal singleton carrier by its earlier descendant genealogy. -/
def CarrierTree.inflate (decoration : Fin 4 → CarrierTree) : CarrierTree → CarrierTree
  | .tip none => .tip none
  | .tip (some a) => decoration a
  | .join x l y r => .join x (l.inflate decoration) y (r.inflate decoration)

/-- Change only edge lengths whose descendant side contains at most one
focal taxon. Such edges can cross the carrier-exchange boundary. -/
def CarrierTree.changeOuter (f : List Bool → ℝ → ℝ) : CarrierTree → CarrierTree
  | .tip a => .tip a
  | .join x l y r =>
      .join (if l.focalCount ≤ 1 then f [false] x else x)
        (l.changeOuter (fun address z => f (false :: address) z))
        (if r.focalCount ≤ 1 then f [true] y else y)
        (r.changeOuter (fun address z => f (true :: address) z))

def fullThresholdWeight (τ : ℝ) (ls : List ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ l ∈ ls, τ ≤ l then 1 else 0

def carrierSwapBC : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def carrierSwapAC : Equiv.Perm (Fin 4) := Equiv.swap 0 2

end ProjectiveCollapse

/- Independent targets: intentional proof holes only below. -/

open ProjectiveCollapse MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapseChallenge

theorem history_topology (p : Fin 6) (j : Fin 3) :
    (geneHistory p j).quartet = pairTopology p := by
  sorry

theorem abc_topology (p : Fin 3) : pairTopology (abcPair p) = p := by
  sorry

theorem early_ab_topology (j : Fin 3) : (geneHistory 0 j).quartet = 0 := by
  sorry

theorem early_cd_topology (j : Fin 3) : (geneHistory 5 j).quartet = 0 := by
  sorry

set_option maxHeartbeats 900000 in
theorem root_score_equal (q : Fin 3) (h : Weight) :
    rootScore q h = rootScore 0 h := by
  sorry

theorem abc_average_equal (q : Fin 3) (v : ℝ≥0∞) :
    abcAverage q v = (1/3 : ℝ≥0∞) * v := by
  sorry

theorem background_equal (t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarBackground t q h = caterpillarBackground t 0 h := by
  sorry

theorem caterpillar_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    caterpillarScore s t 0 h = caterpillarScore s t q h + caterpillarEarly s t h := by
  sorry

theorem balanced_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    balancedScore s t 0 h = balancedScore s t q h + balancedEarly s t h := by
  sorry

theorem caterpillar_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarScore s t q h ≤ caterpillarScore s t 0 h := by
  sorry

theorem balanced_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    balancedScore s t q h ≤ balancedScore s t 0 h := by
  sorry

theorem exp_interval_positive (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.expMeasure r (Ioo a b) := by
  sorry

theorem survival_positive (r t : ℝ) : 0 < survival r t := by
  sorry

theorem root_witness_positive (K : ℝ) (hK : 0 ≤ K) (η : ℝ≥0∞) (hη : 0 < η) :
    0 < rootWitness K η := by
  sorry

theorem root_continuation_lower (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η ≤ rootContinuation r h := by
  sorry

theorem initial_root_lower (s : ℝ) (hs : 0 ≤ s) (K : ℝ) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η * ProbabilityTheory.expMeasure 1 (Ioo 0 s) ≤
      initialAvg s (fun u => rootContinuation (s-u) h) := by
  sorry

theorem balanced_early_positive (s t : ℝ) (hs : 0 < s) (h : Weight)
    (hh : tailPositive h) : 0 < balancedEarly s t h := by
  sorry

theorem caterpillar_early_positive (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (h : Weight) (hh : tailPositive h) : 0 < caterpillarEarly s t h := by
  sorry

theorem threshold_tail_positive (τ : ℝ) : tailPositive (thresholdWeight τ) := by
  sorry

theorem poisson_tail_positive (rate : ℝ) (hrate : 0 < rate) : tailPositive (poissonWeight rate) := by
  sorry

theorem balanced_strict (s t : ℝ) (hs : 0 < s) (q : Fin 3) (hq : q ≠ 0)
    (h : Weight) (hh : tailPositive h) (hfinite : balancedScore s t q h ≠ ∞) :
    balancedScore s t q h < balancedScore s t 0 h := by
  sorry

theorem caterpillar_strict (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : tailPositive h)
    (hfinite : caterpillarScore s t q h ≠ ∞) :
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  sorry

theorem path_exponential (rate : ℝ) (ls : List ℝ) :
    pathUnresolved (collapseProbability rate) ls = collapseProbability rate ls.sum := by
  sorry

theorem collapse_probability_bounds (rate l : ℝ) (hrate : 0 ≤ rate) (hl : 0 ≤ l) :
    0 < collapseProbability rate l ∧ collapseProbability rate l ≤ 1 := by
  sorry

theorem poisson_path_retention (rate : ℝ) (ls : List ℝ) :
    1 - pathUnresolved (collapseProbability rate) ls = 1 - Real.exp (-rate * ls.sum) := by
  sorry

theorem subdivision_iff (c : ℝ → ℝ) : subdivisionCompatible c ↔
    c 0 = 1 ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c (x+y) = c x * c y := by
  sorry

theorem threshold_not_subdivision :
    ¬ subdivisionCompatible (fun x : ℝ => if x < 1 then 1 else 0) := by
  sorry

theorem profile_maximum {Q : Type*} [Fintype Q] [DecidableEq Q]
    (w : Q → Fin 3 → ℝ) (target candidate : Q → Fin 3)
    (h : ∀ q k, k ≠ target q → w q k < w q (target q))
    (hne : candidate ≠ target) :
    ∑ q, w q (candidate q) < ∑ q, w q (target q) := by
  sorry

theorem exp_set_integral_bound (r : ℝ) (hr : 0 < r) (s : Set ℝ)
    (hs : MeasurableSet s) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ s, f x ≤ B) :
    (∫⁻ x in s, f x ∂ProbabilityTheory.expMeasure r) ≤ B := by
  sorry

theorem avg_bound (r : ℝ) (hr : 0 < r) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x, f x ≤ B) : avg r f ≤ B := by
  sorry

theorem initial_bound (t : ℝ) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ Ioo 0 t, f x ≤ B) : initialAvg t f ≤ B := by
  sorry

theorem survival_le_one (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : survival r t ≤ 1 := by
  sorry

theorem root_choice_bound (j : Fin 3) (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootChoice j r h ≤ 1 := by
  sorry

theorem root_continuation_bound (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootContinuation r h ≤ 1 := by
  sorry

theorem root_score_bound (q : Fin 3) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootScore q h ≤ 1 := by
  sorry

theorem after_first_bound (t r : ℝ) (ht : 0 ≤ t) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    afterFirst t r h ≤ 2 := by
  sorry

theorem background_bound (t : ℝ) (ht : 0 ≤ t) (q : Fin 3)
    (h : Weight) (hh : ∀ l, h l ≤ 1) : caterpillarBackground t q h ≤ 3 := by
  sorry

theorem balanced_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    balancedScore s t q h ≠ ∞ := by
  sorry

theorem caterpillar_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    caterpillarScore s t q h ≠ ∞ := by
  sorry

theorem threshold_bounded (τ l : ℝ) : thresholdWeight τ l ≤ 1 := by
  sorry

theorem poisson_bounded (rate l : ℝ) : poissonWeight rate l ≤ 1 := by
  sorry

theorem strict_quartet_signal (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hb : ∀ l, h l ≤ 1) (hp : tailPositive h) :
    balancedScore s t q h < balancedScore s t 0 h ∧
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  sorry

theorem threshold_signal (s t τ : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (thresholdWeight τ) < balancedScore s t 0 (thresholdWeight τ) ∧
    caterpillarScore s t q (thresholdWeight τ) < caterpillarScore s t 0 (thresholdWeight τ) := by
  sorry

theorem poisson_signal (s t rate : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hrate : 0 < rate)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (poissonWeight rate) < balancedScore s t 0 (poissonWeight rate) ∧
    caterpillarScore s t q (poissonWeight rate) < caterpillarScore s t 0 (poissonWeight rate) := by
  sorry

theorem carrier_count_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalCount = t.focalCount := by
  sorry

theorem carrier_set_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalSet = t.focalSet.image p := by
  sorry

theorem carrier_cluster_rename (p : Equiv.Perm (Fin 4))
    (t : CarrierTree) (s : Finset (Fin 4)) :
    (t.rename p).cluster (s.image p) ↔ t.cluster s := by
  sorry

theorem carrier_displays_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree)
    (a b c d : Fin 4) :
    (t.rename p).displays (p a) (p b) (p c) (p d) ↔ t.displays a b c d := by
  sorry

theorem carrier_inner_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).innerEdges = t.innerEdges := by
  sorry

theorem carrier_path_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).pathEdges = t.pathEdges := by
  sorry

theorem carrier_swap_bc (t : CarrierTree) :
    (t.rename carrierSwapBC).displays 0 2 1 3 ↔ t.displays 0 1 2 3 := by
  sorry

theorem carrier_swap_ac (t : CarrierTree) :
    (t.rename carrierSwapAC).displays 2 1 0 3 ↔ t.displays 0 1 2 3 := by
  sorry

theorem carrier_singleton_no_inner (t : CarrierTree) (h : t.focalCount ≤ 1) :
    t.innerEdges = [] := by
  sorry

theorem carrier_count_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).focalCount = t.focalCount := by
  sorry

theorem carrier_inner_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).innerEdges = t.innerEdges := by
  sorry

theorem carrier_path_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1)
    (t : CarrierTree) (ht : t.focalCount = 4) :
    (t.inflate decoration).pathEdges = t.pathEdges := by
  sorry

theorem carrier_count_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).focalCount = t.focalCount := by
  sorry

theorem carrier_inner_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).innerEdges = t.innerEdges := by
  sorry

theorem carrier_path_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).pathEdges = t.pathEdges := by
  sorry

theorem full_threshold_carrier_invariant (τ : ℝ)
    (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    fullThresholdWeight τ (t.rename p).pathEdges = fullThresholdWeight τ t.pathEdges := by
  sorry

theorem full_threshold_of_long_edge (τ l : ℝ) (ls : List ℝ)
    (hl : l ∈ ls) (hτ : τ ≤ l) : fullThresholdWeight τ ls = 1 := by
  sorry

theorem coupling_margin {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (a b : Ω → Fin 4) (j : Fin 4) (hp : ∀ i, 0 ≤ p i)
    (δ ε : ℝ)
    (hgap : δ ≤ ∑ i, p i * ((if a i = 0 then 1 else 0 : ℝ) - (if a i = j then 1 else 0)))
    (herr : (∑ i, if a i = b i then 0 else p i) ≤ ε) :
    δ - 2 * ε ≤ ∑ i, p i * ((if b i = 0 then 1 else 0 : ℝ) - (if b i = j then 1 else 0)) := by
  sorry

theorem bootstrap_loss {Ω : Type*} [Fintype Ω]
    (p f : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    (b η : ℝ) (hb : b < 1) (he : (∑ i, p i * f i) ≤ η) :
    (∑ i, if 1 - f i ≤ b then p i else 0) ≤ η / (1 - b) := by
  sorry

theorem four_point_stable (a b c d A B C D γ : ℝ) (hg : 0 < γ)
    (hgap : a + b + 2 * γ ≤ c + d)
    (ha : |A - a| ≤ γ/4) (hb : |B - b| ≤ γ/4)
    (hc : |C - c| ≤ γ/4) (hd : |D - d| ≤ γ/4) : A + B < C + D := by
  sorry

end ProjectiveCollapseChallenge
