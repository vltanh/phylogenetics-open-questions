module

public import Mathlib.Tactic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace QuartetLog

/-- Relation of the first item to the second in a weak order. -/
inductive Rel where
  | before | tied | after
  deriving DecidableEq, Fintype, Repr

def relation (x y : Nat) : Rel :=
  if x < y then .before else if x = y then .tied else .after

/-- Input oriented as x versus v, y versus v, and x versus y.
Three rank values suffice for all total preorders on three labels. -/
def realizable (xv yv xy : Rel) : Prop :=
  ∃ x y v : Fin 3, relation x v = xv ∧ relation y v = yv ∧ relation x y = xy

instance (xv yv xy : Rel) : Decidable (realizable xv yv xy) := by
  unfold realizable
  infer_instance

def sideRank : Rel → Nat
  | .before => 0
  | .tied => 1
  | .after => 2

/-- The opposite pair is unresolved only inside one strict side. -/
def pivotPrediction (xv yv : Rel) : Option Rel :=
  if xv = yv ∧ xv ≠ .tied then none
  else some (relation (sideRank xv) (sideRank yv))

/-- Which of three named leaves is the outgroup of a forced rooted triplet? -/
inductive Out where
  | x | y | z
  deriving DecidableEq, Repr

/-- Read a nonpivot report from the three pair comparisons in a spine order. -/
def spineRow (xy xz yz : Rel) : Option Out :=
  if xy = .tied then (if xz = .tied then none else some .z)
  else if xz = .tied then some .y
  else if yz = .tied then some .x
  else if xz = .before ∧ yz = .before then some .z
  else if xy = .before then some .y else some .x

/-- The forced triplet from a direct comparison of the three block indices. -/
def rowFromRanks (x y z : Nat) : Option Out :=
  if x = y ∧ y = z then none
  else if x = y then some .z
  else if x = z then some .y
  else if y = z then some .x
  else if x > y ∧ x > z then some .x
  else if y > x ∧ y > z then some .y else some .z

/-- Unit comparison or topology loss on one support. -/
def mismatch {α : Type} [DecidableEq α] (x y : α) : Nat :=
  if x = y then 0 else 1

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving Repr

def Shape.size : Shape → Nat
  | .leaf => 1
  | .fork left right => left.size + right.size

/-- Count leaves whose every sibling subtree on its path to the root has at
most cap leaves. Each child path acquires the opposite child as a sibling. -/
def Shape.balancedCount : Shape → Nat → Nat
  | .leaf, _ => 1
  | .fork left right, cap =>
    (if right.size ≤ cap then left.balancedCount cap else 0) +
    (if left.size ≤ cap then right.balancedCount cap else 0)

/- Full algorithm and cost model. Every subset is drawn from the common label
type Fin n, so recursive calls and outgroup restrictions need no relabelling. -/
inductive LTree (n : Nat) where
  | leaf (x : Fin n)
  | fork (left right : LTree n)

def LTree.labels {n : Nat} : LTree n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => l.labels ++ r.labels

def LTree.on {n : Nat} (t : LTree n) (X : Finset (Fin n)) : Prop :=
  t.labels.Nodup ∧ t.labels.toFinset = X

def LTree.commonDepth {n : Nat} (x y : Fin n) : LTree n → Nat
  | .leaf _ => 0
  | .fork l r =>
    if x ∈ l.labels ∧ y ∈ l.labels then 1 + l.commonDepth x y
    else if x ∈ r.labels ∧ y ∈ r.labels then 1 + r.commonDepth x y else 0

abbrev Labels (n : Nat) := Finset (Fin n)
abbrev RootTable (n : Nat) := Labels n → Fin n
abbrev QuartetTable (n : Nat) := Labels n → Labels n
abbrev Blocks (n : Nat) := List (List (Fin n))

def rootValid {n : Nat} (q : RootTable n) : Prop :=
  ∀ s, s.card = 3 → q s ∈ s

/-- A report is either side of the observed 2|2 split. -/
def quartetValid {n : Nat} (q : QuartetTable n) : Prop :=
  ∀ s, s.card = 4 → q s ⊆ s ∧ (q s).card = 2

def rootAgreement {n : Nat} (t : LTree n) (s : Labels n) (out : Fin n) : Prop :=
  out ∈ s ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ≠ out ∧ y ≠ out ∧
    t.commonDepth x out < t.commonDepth x y

def quartetAgreement {n : Nat} (t : LTree n) (s reported : Labels n) : Prop :=
  ∃ a b c d : Fin n, s = {a,b,c,d} ∧ reported = {a,b} ∧
    t.commonDepth a c + t.commonDepth b d < t.commonDepth a b + t.commonDepth c d ∧
    t.commonDepth a d + t.commonDepth b c < t.commonDepth a b + t.commonDepth c d

noncomputable def rootCost {n : Nat} (q : RootTable n) (X : Labels n) (t : LTree n) : Nat := by
  classical
  exact ((X.powersetCard 3).filter (fun s => ¬ rootAgreement t s (q s))).card

noncomputable def quartetCost {n : Nat} (q : QuartetTable n) (X : Labels n)
    (t : LTree n) : Nat := by
  classical
  exact ((X.powersetCard 4).filter (fun s => ¬ quartetAgreement t s (q s))).card

def observed {n : Nat} (q : RootTable n) (r x y : Fin n) : Rel :=
  if q {r,x,y} = r then .tied else if q {r,x,y} = y then .before else .after

inductive Method where
  | fractional | marked
  deriving DecidableEq

def Method.fitFactor : Method → Nat
  | .fractional => 3
  | .marked => 9

def Method.localFactor : Method → Nat
  | .fractional => 29
  | .marked => 72

abbrev Reports (n : Nat) := Fin n → Fin n → Rel

def badSet {n : Nat} (p : Reports n) (t : Labels n) : Prop :=
  ∃ x ∈ t, ∃ y ∈ t, ∃ v ∈ t, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
    ¬ realizable (p x v) (p y v) (p x y)

noncomputable def badSets {n : Nat} (p : Reports n) (X : Labels n) : Finset (Labels n) := by
  classical
  exact (X.powersetCard 3).filter (badSet p)

def mass {n : Nat} (h : Labels n → ℚ) (X : Labels n) : ℚ :=
  ∑ e ∈ X.powersetCard 2, h e

def feasible {n : Nat} (p : Reports n) (X : Labels n) (h : Labels n → ℚ) : Prop :=
  (∀ e ∈ X.powersetCard 2, 0 ≤ h e) ∧ ∀ t ∈ badSets p X, 1 ≤ mass h t

noncomputable def chooseCover {n : Nat} (method : Method) (p : Reports n)
    (X : Labels n) : Labels n → ℚ := by
  classical
  match method with
  | .marked =>
    let marks := (badSets p X).toList.foldl (fun hit t =>
      let edges := t.powersetCard 2
      if Disjoint hit edges then hit ∪ edges else hit) ∅
    exact fun e => if e ∈ marks then 1 else 0
  | .fractional =>
    let optimal := fun h => feasible p X h ∧ ∀ g, feasible p X g → mass h X ≤ mass g X
    exact if h : ∃ g, optimal g then Classical.choose h else fun _ => 0

/-- Apply a symmetric predicate to the endpoints of a two-set. -/
noncomputable def edgeTest {n : Nat} (test : Fin n → Fin n → Prop) (edge : Labels n) : Prop :=
  match edge.toList with
  | [x,y] => test x y
  | _ => False

noncomputable def localRemoved {n : Nat} (p : Reports n) (X : Labels n)
    (v : Fin n) : Finset (Labels n) := by
  classical
  exact (X.powersetCard 2).filter (edgeTest (fun x y =>
    x = v ∨ y = v ∨ pivotPrediction (p x v) (p y v) ≠ none))

noncomputable def localOrderCost {n : Nat} (p : Reports n) (X : Labels n) (v : Fin n) : Nat := by
  classical
  exact ((localRemoved p X v).filter (edgeTest (fun x y =>
    x ≠ v ∧ y ≠ v ∧ ∃ z, pivotPrediction (p x v) (p y v) = some z ∧ z ≠ p x y))).card

noncomputable def fitSteps {n : Nat} (p : Reports n) (h : Labels n → ℚ) :
    Nat → Labels n → Blocks n
  | 0, _ => []
  | fuel+1, X => by
    classical
    let cheap := X.toList.find? (fun v =>
      decide ((localOrderCost p X v : ℚ) ≤ 3 * ∑ e ∈ localRemoved p X v, h e))
    match cheap.orElse (fun _ => X.toList.head?) with
    | none => exact []
    | some v =>
      let side := fun s : Rel => (X.erase v).filter (fun x => p x v = s)
      exact fitSteps p h fuel (side .before) ++
        [(insert v (side .tied)).toList] ++ fitSteps p h fuel (side .after)

noncomputable def fitBlocks {n : Nat} (how : Method) (p : Reports n)
    (X : Labels n) : Blocks n :=
  fitSteps p (chooseCover how p X) X.card X

def partitions {n : Nat} (b : Blocks n) (X : Labels n) : Prop :=
  (∀ s ∈ b, s ≠ []) ∧ b.flatten.Nodup ∧ b.flatten.toFinset = X

def blockIndex {n : Nat} (b : Blocks n) (x : Fin n) : Nat :=
  b.findIdx (fun row => decide (x ∈ row))

noncomputable def orderCost {n : Nat} (p : Reports n) (X : Labels n) (b : Blocks n) : Nat := by
  classical
  exact ((X.powersetCard 2).filter (edgeTest (fun x y =>
    relation (blockIndex b x) (blockIndex b y) ≠ p x y))).card

def comb {n : Nat} (spare : Fin n) : List (Fin n) → LTree n
  | [] => .leaf spare
  | x :: xs => xs.foldl (fun t y => .fork t (.leaf y)) (.leaf x)

def assemble {n : Nat} (r : Fin n) (subs : List (LTree n)) : LTree n :=
  subs.foldl LTree.fork (.leaf r)

/-- Minimize the advertised observed score, taking the first encountered tie. -/
def pickMin {α : Type} (xs : List α) (score : α → Nat) : Option α :=
  xs.foldl (fun winner x =>
    match winner with
    | none => some x
    | some w => if score x < score w then some x else some w) none

noncomputable def forcedCost {n : Nat} (q : RootTable n) (X : Labels n)
    (r : Fin n) (b : Blocks n) : Nat := by
  classical
  let fill := assemble r (b.map (comb r))
  exact ((X.powersetCard 3).filter (fun s =>
    (¬ ∃ block ∈ b, s ⊆ block.toFinset) ∧ ¬ rootAgreement fill s (q s))).card

noncomputable def rootedSolve {n : Nat} (how : Method) (q : RootTable n) (spare : Fin n) :
    Nat → Labels n → LTree n
  | 0, X => comb spare X.toList
  | fuel+1, X => by
    classical
    if X.card ≤ 2 then exact comb spare X.toList else
      let candidates := X.toList.map (fun r => (r, fitBlocks how (observed q r) (X.erase r)))
      let retained := candidates.filter (fun c =>
        c.2.all (fun b => decide (8*b.length ≤ 7*X.card)))
      match pickMin retained (fun c => forcedCost q X c.1 c.2) with
      | none => exact comb spare X.toList
      | some (r,b) =>
        exact assemble r (b.map (fun block => rootedSolve how q spare fuel block.toFinset))

noncomputable def anchored {n : Nat} (q : QuartetTable n) (a : Fin n) : RootTable n :=
  fun s => (s.toList.find? (fun x =>
    decide ((a ∈ q (insert a s)) ↔ (x ∈ q (insert a s))))).getD a

noncomputable def quartetSolve {n : Nat} (how : Method) (q : QuartetTable n)
    (spare : Fin n) : LTree n :=
  let X : Labels n := Finset.univ
  let trees := X.toList.map (fun a =>
    LTree.fork (.leaf a) (rootedSolve how (anchored q a) spare n (X.erase a)))
  (pickMin trees (quartetCost q X)).getD (.leaf spare)

/-- One plus the smallest d with (8/7)^d ≥ m. A search to 7m suffices
by Bernoulli's inequality, also for m=0. -/
def levelLimit (m : Nat) : Nat :=
  1 + ((List.range (7*m+1)).find? (fun d => decide (m*7^d ≤ 8^d))).getD (7*m)

end QuartetLog
-- END SHARED DEFINITIONS

namespace QuartetLogChallenge
open QuartetLog

/-- Lemma 2, all opposite pairs of a bad triangle are resolved. -/
theorem bad_resolved (xv yv xy : Rel) (h : ¬ realizable xv yv xy) :
    pivotPrediction xv yv ≠ none := by
  sorry

/-- Lemma 2, each local mismatch witnesses a bad triangle. -/
theorem mismatch_bad (xv yv xy p : Rel) (h : pivotPrediction xv yv = some p)
    (diff : p ≠ xy) : ¬ realizable xv yv xy := by
  sorry

/-- Lemma 2, existence of an affordable order pivot. -/
theorem affordable_pivot {α : Type} (s : Finset α) (ne : s.Nonempty)
    (cost mass : α → ℚ) (h : ∑ v ∈ s, cost v ≤ 3 * ∑ v ∈ s, mass v) :
    ∃ v ∈ s, cost v ≤ 3 * mass v := by
  sorry

/-- Lemma 2, total charging to removed edge mass. -/
theorem cover_total {α : Type} (nodes : Finset α) (cost mass : α → ℚ)
    (h : ∀ i ∈ nodes, cost i ≤ 3 * mass i) :
    ∑ i ∈ nodes, cost i ≤ 3 * ∑ i ∈ nodes, mass i := by
  sorry

/-- Section 4, unit-cost triangle inequality. -/
theorem mismatch_triangle {α : Type} [DecidableEq α] (x y z : α) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  sorry

/-- Section 4, Hamming metric on complete supports. -/
theorem table_triangle {α β : Type} [DecidableEq β] (rows : Finset α)
    (f g h : α → β) : ∑ i ∈ rows, mismatch (f i) (h i) ≤
    (∑ i ∈ rows, mismatch (f i) (g i)) + ∑ i ∈ rows, mismatch (g i) (h i) := by
  sorry

/-- Lemma 3, nonpivot forced triplet from ordered classes. -/
theorem spine_by_comparisons (x y z : Nat) :
    spineRow (relation x y) (relation x z) (relation y z) = rowFromRanks x y z := by
  sorry

/-- Lemma 3, identical comparisons on a forced support. -/
theorem forced_agreement (x y z a b c : Nat) (hxy : relation x y = relation a b)
    (hxz : relation x z = relation a c) (hyz : relation y z = relation b c) :
    rowFromRanks x y z = rowFromRanks a b c := by
  sorry

/-- Lemma 4, all paths within a small clade. -/
theorem small_shape_balanced (t : Shape) (cap : Nat) (h : t.size ≤ cap) :
    t.balancedCount cap = t.size := by
  sorry

/-- Lemma 4, number of balanced leaves in a rooted binary shape. -/
theorem many_balanced (t : Shape) (cap : Nat) (large : cap < t.size)
    (upper : t.size ≤ 2 * cap + 1) : cap < t.balancedCount cap := by
  sorry

/-- Lemma 4, low-error pivot among balanced leaves. -/
theorem cheap_balanced {α : Type} (s : Finset α) (ne : s.Nonempty)
    (errors : α → ℚ) (m k : ℚ) (positive : 0 < m) (nonneg : 0 ≤ k)
    (large : 3*m ≤ 4*(s.card : ℚ)) (budget : ∑ r ∈ s, errors r ≤ 3*k) :
    ∃ r ∈ s, m * errors r ≤ 4*k := by
  sorry

/-- Section 4, fit distance at a good pivot. -/
theorem fit_radius (m k e d factor : ℚ) (hm : 0 ≤ m) (ha : 0 ≤ factor+1)
    (pivot : m*e ≤ 4*k) (fit : d ≤ (factor+1)*e) :
    m*d ≤ 4*(factor+1)*k := by
  sorry

/-- Lemma 5, sum of squared true block sizes. -/
theorem small_square_sum {α : Type} (blocks : Finset α) (u : α → ℚ)
    (a : ℚ) (nonneg : ∀ i ∈ blocks, 0 ≤ u i) (maximum : ∀ i ∈ blocks, u i ≤ a) :
    (∑ i ∈ blocks, (u i)^2) ≤ a * ∑ i ∈ blocks, u i := by
  sorry

/-- Lemma 5, packing when the largest group is at most half. -/
theorem packing_small (b a c d : ℚ) (bpos : 0 ≤ b) (small : 2*a ≤ b)
    (incidence : b*b-b*a ≤ 2*d) : c*(b-c) ≤ d := by
  sorry

/-- Lemma 5, packing when the largest group is at least half. -/
theorem packing_large (b a c d : ℚ) (large : b ≤ 2*a) (cap : a ≤ c)
    (cross : a*(b-a) ≤ d) : c*(b-c) ≤ d := by
  sorry

/-- Lemma 5, strict lower bound on discrepant pairs. -/
theorem packing_gap (m b d : ℚ) (positive : 0 < m) (oversize : 7*m < 8*b)
    (packing : (3*m/4)*(b-3*m/4) ≤ d) : 3*m^2 < 32*d := by
  sorry

/-- Lemma 5, table cost when the good pivot is rejected. -/
theorem rejected_cost (m k d rows factor : ℚ) (hm : 0 < m)
    (packing : 3*m^2 < 32*d) (fit : m*d ≤ 4*(factor+1)*k)
    (table : 6*rows ≤ m^3) : 9*rows < 64*(factor+1)*k := by
  sorry

/-- Theorem 1, fractional per-call constant. -/
theorem fractional_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(3+1))*k ∨ 9*cost < 64*(3+1)*k) :
    cost ≤ 29*k := by
  sorry

/-- Theorem 1, marked-pair per-call constant. -/
theorem integral_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(9+1))*k ∨ 9*cost < 64*(9+1)*k) :
    cost ≤ 72*k := by
  sorry

/-- Theorem 1, charging disjoint subproblems at one depth. -/
theorem level_charging {α : Type} (nodes : Finset α) (cost errors : α → ℚ)
    (C k : ℚ) (hC : 0 ≤ C) (localBound : ∀ i ∈ nodes, cost i ≤ C*errors i)
    (budget : ∑ i ∈ nodes, errors i ≤ k) : ∑ i ∈ nodes, cost i ≤ C*k := by
  sorry

/-- Theorem 1, summing over recursion depths. -/
theorem rooted_charging (levels : Nat) (cost : Fin levels → ℚ) (C k : ℚ)
    (perLevel : ∀ i, cost i ≤ C*k) : ∑ i, cost i ≤ levels*(C*k) := by
  sorry

/-- Theorem 1, geometric size decay. -/
theorem path_decay (sizes : Nat → ℚ) (shrink : ∀ i, 8*sizes (i+1) ≤ 7*sizes i)
    (d : Nat) : (8:ℚ)^d * sizes d ≤ (7:ℚ)^d * sizes 0 := by
  sorry

/-- Theorem 1, quartet outgroup transfer arithmetic. -/
theorem anchor_transfer (n k e f returned : ℚ) (size : 4 ≤ n) (hf : 0 ≤ f)
    (cheap : n*e ≤ 4*k) (loss : returned ≤ k+(n-3)*(1+f)*e) :
    n*returned ≤ (n+4*(n-3)*(1+f))*k := by
  sorry

/-- Corollary 6, representative and baseline arithmetic. -/
theorem dense_reports (full baseline representative k f : ℚ) (hf : 0 ≤ f)
    (base : baseline ≤ k) (opt : representative ≤ k)
    (returned : full ≤ baseline+f*representative) : full ≤ (f+1)*k := by
  sorry

/-- Lemma 2, approximation of the full ordered partition fitter. -/
theorem ordered_fit (n : Nat) (how : Method) (q : RootTable n) (valid : rootValid q)
    (X : Labels n) (r : Fin n) (outside : r ∉ X) (b : Blocks n) (hb : partitions b X) :
    let p := observed q r
    let fitted := fitBlocks how p X
    partitions fitted X ∧ orderCost p X fitted ≤ how.fitFactor * orderCost p X b := by
  sorry

/-- Theorem 1, rooted algorithm on complete labelled triplet data. -/
theorem rooted_algorithm (n : Nat) (how : Method) (q : RootTable n)
    (X : Labels n) (large : 1 ≤ X.card) (valid : ∀ s ⊆ X, s.card = 3 → q s ∈ s)
    (spare : Fin n) (ref : LTree n) (href : ref.on X) (fuel : Nat) (hFuel : X.card ≤ fuel) :
    let t := rootedSolve how q spare fuel X
    t.on X ∧ rootCost q X t ≤ how.localFactor * levelLimit X.card * rootCost q X ref := by
  sorry

/-- Theorem 1, unrooted algorithm on complete labelled quartet data. -/
theorem quartet_algorithm (n : Nat) (large : 4 ≤ n) (how : Method)
    (q : QuartetTable n) (valid : quartetValid q) (spare : Fin n)
    (ref : LTree n) (href : ref.on Finset.univ) :
    let t := quartetSolve how q spare
    t.on Finset.univ ∧ n * quartetCost q Finset.univ t ≤
      (n + 4*(n-3)*(1+how.localFactor*levelLimit (n-1))) * quartetCost q Finset.univ ref := by
  sorry

end QuartetLogChallenge
