import Mathlib

/-! Canonical definitions shared byte-for-byte with the independent Challenge.
The time profile is indexed from zero. A ranked rooted tree is unchanged during
length moves; its internal rank i receives clock value u i. -/
namespace CompressedDCT

abbrev Profile := ℕ → ℕ

def raised (r : ℕ) (u : Profile) : Profile := fun j => max (u j) (r + j)

def clearOne (k : ℕ) (u : Profile) : Profile :=
  fun j => if u j = k + j then u j + 1 else u j

def sweep (k : ℕ) : ℕ → Profile → Profile
  | 0, u => u
  | s + 1, u => clearOne (k + s) (sweep k s u)

def charge (N k : ℕ) (u : Profile) : ℕ :=
  ∑ j ∈ Finset.range N, if u j = k + j then 1 else 0

def sweepCharge (N k : ℕ) : ℕ → Profile → ℕ
  | 0, _ => 0
  | s + 1, u => sweepCharge N k s u + charge N (k + s) (sweep k s u)

def mass (N : ℕ) (u : Profile) : ℕ := ∑ j ∈ Finset.range N, u j

def ClockValid (N : ℕ) (u : Profile) : Prop :=
  (∀ i, i < N → 0 < u i) ∧
  (∀ i j, i < j → j < N → u i < u j)

def ClockStep (N : ℕ) (u v : Profile) : Prop :=
  ClockValid N u ∧ ClockValid N v ∧
    ∃ i, i < N ∧
      (v = Function.update u i (u i + 1) ∨
       u = Function.update v i (v i + 1))

inductive ClockPath (N : ℕ) : Profile → Profile → ℕ → Prop
  | refl (u) : ClockPath N u u 0
  | snoc {u v w k} : ClockPath N u v k → ClockStep N v w →
      ClockPath N u w (k + 1)

/-- The exact rooted binary shape, with an internal-rank label at each fork. -/
inductive Shape (α : Type*)
  | leaf : α → Shape α
  | fork : ℕ → Shape α → Shape α → Shape α
  deriving DecidableEq

def ranks {α : Type*} : Shape α → Finset ℕ
  | .leaf _ => ∅
  | .fork r a b => insert r (ranks a ∪ ranks b)

def Ranked {α : Type*} (N : ℕ) : Shape α → Prop
  | .leaf _ => True
  | .fork r a b => r < N ∧ Ranked N a ∧ Ranked N b ∧
      (∀ q ∈ ranks a ∪ ranks b, q < r)

def Timed {α : Type*} (u : Profile) : Shape α → Prop
  | .leaf _ => True
  | .fork r a b => 0 < u r ∧ Timed u a ∧ Timed u b ∧
      (∀ q ∈ ranks a ∪ ranks b, u q < u r)

def Laminar {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The phases of a target tree are indexed 0,...,N-1. At phase i,
there are at most N-1-i crossings and N-i upward length blocks.
This charge function also counts the final downward block. -/
def phaseBudget (N i : ℕ) : ℕ := (N - i) + 2 * (N - (i + 1)) + 1

/-- A phase's encountered occupied ranks, strictly decreasing toward i.
A list can be empty when no topology/rank event is needed. -/
def DescentRanks (N i : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (fun a b => b < a) ∧ ∀ j ∈ xs, i < j ∧ j < N

end CompressedDCT

namespace CompressedDCT

def rankBag {α : Type*} : Shape α → Multiset ℕ
  | .leaf _ => 0
  | .fork r x y => {r} + rankBag x + rankBag y

def leafBag {α : Type*} : Shape α → Multiset α
  | .leaf a => {a}
  | .fork _ x y => leafBag x + leafBag y

def Unique {α : Type*} (t : Shape α) : Prop :=
  (rankBag t).Nodup ∧ (leafBag t).Nodup

def DCTValid {α : Type*} (N : ℕ) (u : Profile) (t : Shape α) : Prop :=
  Ranked N t ∧ Unique t ∧ ranks t = Finset.range N ∧ ClockValid N u

def leaves {α : Type*} [DecidableEq α] : Shape α → Finset α
  | .leaf a => {a}
  | .fork _ x y => leaves x ∪ leaves y

def mapRanks {α : Type*} (f : ℕ → ℕ) : Shape α → Shape α
  | .leaf a => .leaf a
  | .fork r x y => .fork (f r) (mapRanks f x) (mapRanks f y)

def lca {α : Type*} [DecidableEq α] (a b : α) : Shape α → Option ℕ
  | .leaf _ => none
  | .fork r x y =>
      if a ∈ leaves x ∧ b ∈ leaves x then lca a b x
      else if a ∈ leaves y ∧ b ∈ leaves y then lca a b y
      else some r

inductive Subtree {α : Type*} (s : Shape α) : Shape α → Prop
  | here : Subtree s s
  | left {r x y} : Subtree s x → Subtree s (.fork r x y)
  | right {r x y} : Subtree s y → Subtree s (.fork r x y)

def RootBelow {α : Type*} (i : ℕ) : Shape α → Prop
  | .leaf _ => True
  | .fork r _ _ => r < i

/-- Concrete elementary topology/rank changes. Validity is required at both
ends, exactly as in the source graph; length moves use ClockStep. -/
inductive TopologyEvent {α : Type*} (N : ℕ) (u : Profile) :
    Shape α → Shape α → Prop
  | rank (i : ℕ) (t : Shape α)
      (h0 : DCTValid N u t)
      (h1 : DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t))
      (unit : u (i + 1) = u i + 1) :
      TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t)
  | nni (i : ℕ) (x y z : Shape α)
      (h0 : DCTValid N u (.fork (i + 1) (.fork i x y) z))
      (h1 : DCTValid N u (.fork (i + 1) (.fork i x z) y))
      (unit : u (i + 1) = u i + 1) :
      TopologyEvent N u (.fork (i + 1) (.fork i x y) z)
        (.fork (i + 1) (.fork i x z) y)

end CompressedDCT

namespace CompressedDCT

/-- Raise the high-ranked suffix, retaining the original off-domain values. -/
def suffix (N k : ℕ) (u v : Profile) : Profile :=
  fun j => if k ≤ j ∧ j < N then v j else u j

end CompressedDCT

namespace CompressedDCT

inductive Context (α : Type*)
  | hole
  | left : ℕ → Context α → Shape α → Context α
  | right : ℕ → Shape α → Context α → Context α

def plug {α : Type*} : Context α → Shape α → Shape α
  | .hole, t => t
  | .left r c y, t => .fork r (plug c t) y
  | .right r x c, t => .fork r x (plug c t)

def outside {α : Type*} [DecidableEq α] : Context α → Finset α
  | .hole => ∅
  | .left _ c y => outside c ∪ leaves y
  | .right _ x c => leaves x ∪ outside c

/-- Retain either raw child order; no quotient or definitional reorientation
of the ordered Shape syntax is assumed. -/
def forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) : Shape α :=
  if forward then .fork r x y else .fork r y x

/-- Actual occupied-rank crossings, with the unique local NNI orientation.
The time-gap jump is accounted for separately; these events have unit cost.
An event contains no abstract assumption about how the MRCA rank changes. -/
inductive Crossing {α : Type*} [DecidableEq α] (a b : α) :
    Shape α → ℕ → Shape α → ℕ → Prop
  | rank (i : ℕ) (t : Shape α) (hat : lca a b t = some (i + 1))
      (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
        RootBelow i x ∧ RootBelow i y) :
      Crossing a b t (i + 1) (mapRanks (Equiv.swap i (i + 1)) t) i
  | nni (i : ℕ) (c : Context α) (x y z : Shape α)
      (ha : a ∈ leaves x) (hb : b ∈ leaves z)
      (hxz : Disjoint (leaves x) (leaves z))
      (hyz : Disjoint (leaves y) (leaves z))
      (haout : a ∉ outside c) (hbout : b ∉ outside c) :
      Crossing a b (plug c (.fork (i + 1) (.fork i x y) z)) (i + 1)
        (plug c (.fork (i + 1) (.fork i x z) y)) i
  | oriented (i : ℕ) (outer inner : Bool) (c : Context α) (x y z : Shape α)
      (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
      (hxz : Disjoint (leaves x) (leaves z))
      (hyz : Disjoint (leaves y) (leaves z))
      (haout : a ∉ outside c) (hbout : b ∉ outside c) :
      Crossing a b
        (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)) (i + 1)
        (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) i

inductive CrossingRun {α : Type*} [DecidableEq α] (a b : α) :
    Shape α → ℕ → Shape α → ℕ → ℕ → Prop
  | refl (t : Shape α) (j : ℕ) : CrossingRun a b t j t j 0
  | step {s t v : Shape α} {j k i c : ℕ} :
      Crossing a b s j t k → CrossingRun a b t k v i c →
      CrossingRun a b s j v i (c + 1)

end CompressedDCT

namespace CompressedDCT

/-- Source gap step: move exactly the initial occupied consecutive block. -/
def sourcePush (k : ℕ) (u : Profile) : Profile :=
  fun j => if ∀ i ≤ j, u i = k + i then u j + 1 else u j

end CompressedDCT

namespace CompressedDCT

def tailProfile (p : ℕ) (u : Profile) : Profile := fun j => u (p + j)

/-- Replace exactly the unprocessed suffix, preserving the fixed prefix and
all coordinates outside the finite raw-tree domain. -/
def splice (N p : ℕ) (u v : Profile) : Profile :=
  fun j => if p ≤ j ∧ j < N then v (j - p) else u j

def offsetRaised (N p r : ℕ) (u : Profile) : Profile :=
  splice N p u (raised r (tailProfile p u))

def downOne (i : ℕ) (u : Profile) : Profile := Function.update u i (u i - 1)

def downSteps (i : ℕ) : ℕ → Profile → Profile
  | 0, u => u
  | d + 1, u => downOne i (downSteps i d u)

abbrev State (α : Type*) := Profile × Shape α

/-- A source event script groups one absent-time interval, one monotone downward
interval, or one unchanged source topology operation. Topology functions are
shared verbatim: the compiler changes only how length moves are evaluated. -/
inductive Event (α : Type*)
  | gap : ℕ → ℕ → ℕ → Event α
  | lower : ℕ → ℕ → Event α
  | topology : (Shape α → Shape α) → Event α

def sourceApply {α : Type*} (N : ℕ) : Event α → State α → State α
  | .gap p k s, (u, t) => (splice N p u (sweep k s (tailProfile p u)), t)
  | .lower i r, (u, t) => (downSteps i (u i - r) u, t)
  | .topology f, (u, t) => (u, f t)

def compiledApply {α : Type*} (N : ℕ) : Event α → State α → State α
  | .gap p k s, (u, t) => (offsetRaised N p (k + s) u, t)
  | .lower i r, (u, t) => (Function.update u i r, t)
  | .topology f, (u, t) => (u, f t)

def sourceCost {α : Type*} (N : ℕ) : Event α → State α → ℕ
  | .gap p k s, (u, _) => sweepCharge (N - p) k s (tailProfile p u)
  | .lower i r, (u, _) => u i - r
  | .topology _, _ => 1

def compiledCost {α : Type*} (N : ℕ) : Event α → State α → ℕ
  | .gap p k s, (u, _) => ∑ j ∈ Finset.range (N - p),
      (raised (k + s) (tailProfile p u) j - tailProfile p u j)
  | .lower i r, (u, _) => u i - r
  | .topology _, _ => 1

def GoodEvent {α : Type*} (N : ℕ) : Event α → State α → Prop
  | .gap p k _, (u, _) => p ≤ N ∧ ∀ j, j < N - p → k + j ≤ u (p + j)
  | .lower i r, (u, _) => r ≤ u i
  | .topology _, _ => True

def runSource {α : Type*} (N : ℕ) : List (Event α) → State α → State α × ℕ
  | [], st => (st, 0)
  | e :: es, st =>
      let tail := runSource N es (sourceApply N e st)
      (tail.1, sourceCost N e st + tail.2)

def runCompiled {α : Type*} (N : ℕ) : List (Event α) → State α → State α × ℕ
  | [], st => (st, 0)
  | e :: es, st =>
      let tail := runCompiled N es (compiledApply N e st)
      (tail.1, compiledCost N e st + tail.2)

inductive SourceReady {α : Type*} (N : ℕ) : List (Event α) → State α → Prop
  | nil (st) : SourceReady N [] st
  | cons {e es st} : GoodEvent N e st →
      SourceReady N es (sourceApply N e st) → SourceReady N (e :: es) st

end CompressedDCT
