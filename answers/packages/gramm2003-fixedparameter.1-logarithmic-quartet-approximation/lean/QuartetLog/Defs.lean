module

public import Mathlib.Tactic

@[expose] public section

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

noncomputable def quartetErrors {n : Nat} (q : QuartetTable n) (X : Labels n)
    (t : LTree n) : Finset (Labels n) := by
  classical
  exact (X.powersetCard 4).filter (fun s => ¬ quartetAgreement t s (q s))

noncomputable def quartetCost {n : Nat} (q : QuartetTable n) (X : Labels n) (t : LTree n) : Nat :=
  (quartetErrors q X t).card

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

def keepLowerScore {α : Type} (score : α → Nat) (winner : Option α) (x : α) : Option α :=
  match winner with
  | none => some x
  | some w => if score x < score w then some x else some w

/-- Minimize the advertised observed score, taking the first encountered tie. -/
def pickMin {α : Type} (xs : List α) (score : α → Nat) : Option α :=
  xs.foldl (keepLowerScore score) none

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
