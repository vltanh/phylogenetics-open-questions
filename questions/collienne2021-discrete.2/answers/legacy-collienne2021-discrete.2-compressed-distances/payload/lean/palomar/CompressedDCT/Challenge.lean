import Mathlib

/-! Independent challenge. Only target proofs below are placeholders.
The canonical raw-tree and script definitions are copied verbatim. -/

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

namespace CompressedDCT

theorem clear_raised (k : ℕ) (u : Profile) :
    clearOne k (raised k u) = raised (k + 1) u := by
  sorry

theorem sweep_raised (k s : ℕ) (u : Profile) :
    sweep k s (raised k u) = raised (k + s) u := by
  sorry

theorem raised_eq_self {k N : ℕ} {u : Profile}
    (h : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → raised k u j = u j := by
  sorry

theorem raised_monotone (r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ raised r u j := by
  sorry

theorem raised_clock_valid {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (r : ℕ) : ClockValid N (raised r u) := by
  sorry

theorem occupied_prefix {N k : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j)
    (spacing : ∀ i j, i ≤ j → j < N → u i + (j - i) ≤ u j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) (hat : u j = k + j) :
    u i = k + i := by
  sorry

theorem clear_mass (N k : ℕ) (u : Profile) :
    mass N (clearOne k u) = mass N u + charge N k u := by
  sorry

theorem sweep_mass (N k s : ℕ) (u : Profile) :
    mass N (sweep k s u) = mass N u + sweepCharge N k s u := by
  sorry

theorem raised_cost (N r : ℕ) (u : Profile) :
    (∑ j ∈ Finset.range N, (raised r u j - u j)) + mass N u =
      mass N (raised r u) := by
  sorry

theorem raised_height_bound {N m r : ℕ} {u : Profile}
    (hu : ∀ j, j < N → u j ≤ m)
    (room : r + N ≤ m + 1) :
    ∀ j, j < N → raised r u j ≤ m := by
  sorry

theorem clock_gives_timed {α : Type*} {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (t : Shape α) (ht : Ranked N t) : Timed u t := by
  sorry

theorem update_between {N i a b c : ℕ} {u : Profile}
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    ClockValid N (Function.update u i c) := by
  sorry

theorem length_block_up {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i a) (Function.update u i (a + d)) d := by
  sorry

theorem clock_path_reverse {N k : ℕ} {u v : Profile}
    (h : ClockPath N u v k) : ClockPath N v u k := by
  sorry

theorem length_block_down {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i (a + d)) (Function.update u i a) d := by
  sorry

theorem two_representatives {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (lam : Laminar F)
    {A B D : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F)
    (hab : Disjoint A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a ∈ D ∧ b ∈ D) ↔ A ∪ B ⊆ D := by
  sorry

theorem crossing_bound (i j : ℕ) (h : i < j) :
    j - 1 - i < j - i := by
  sorry

theorem descent_length_bound {N i : ℕ} {xs : List ℕ}
    (h : DescentRanks N i xs) : xs.length ≤ N - (i + 1) := by
  sorry

theorem phase_block_bound {N i up down cross : ℕ}
    (hi : i < N) (hu : up ≤ N - i)
    (hc : cross ≤ N - (i + 1)) (hd : down ≤ cross + 1) :
    up + down + cross ≤ phaseBudget N i := by
  sorry

theorem total_block_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, phaseBudget N i) ≤ 2 * N ^ 2 := by
  sorry

theorem leaves_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ) (t : Shape α) :
    leaves (mapRanks f t) = leaves t := by
  sorry

theorem lca_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ)
    (a b : α) (t : Shape α) :
    lca a b (mapRanks f t) = Option.map f (lca a b t) := by
  sorry

theorem rank_crossing_lca {α : Type*} [DecidableEq α]
    {i : ℕ} {a b : α} {t : Shape α} (h : lca a b t = some (i + 1)) :
    lca a b (mapRanks (Equiv.swap i (i + 1)) t) = some i := by
  sorry

theorem nni_bags {α : Type*} (i : ℕ) (x y z : Shape α) :
    rankBag (.fork (i + 1) (.fork i x y) z) =
      rankBag (.fork (i + 1) (.fork i x z) y) ∧
    leafBag (.fork (i + 1) (.fork i x y) z) =
      leafBag (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_unique {α : Type*} (i : ℕ) (x y z : Shape α)
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    Unique (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_ranked {α : Type*} {N i : ℕ} {x y z : Shape α}
    (h : Ranked N (.fork (i + 1) (.fork i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_crossing_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (.fork (i + 1) (.fork i x y) z) = some (i + 1) ∧
    lca a b (.fork (i + 1) (.fork i x z) y) = some i := by
  sorry

theorem nni_preserves_lower_subtree {α : Type*} {i : ℕ}
    {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (.fork (i + 1) (.fork i x y) z)) :
    Subtree s (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem subtree_mapRanks {α : Type*} (f : ℕ → ℕ) {s t : Shape α}
    (h : Subtree s t) : Subtree (mapRanks f s) (mapRanks f t) := by
  sorry

theorem mapRanks_fixed {α : Type*} (f : ℕ → ℕ) (t : Shape α)
    (h : ∀ q ∈ ranks t, f q = q) : mapRanks f t = t := by
  sorry

theorem rank_preserves_lower_subtree {α : Type*} {i : ℕ} {s t : Shape α}
    (small : ∀ q ∈ ranks s, q < i) (h : Subtree s t) :
    Subtree s (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem leaves_forkWith {α : Type*} [DecidableEq α]
    (forward : Bool) (r : ℕ) (x y : Shape α) :
    leaves (forkWith forward r x y) = leaves x ∪ leaves y := by
  sorry

theorem ranks_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    ranks (forkWith forward r x y) = insert r (ranks x ∪ ranks y) := by
  sorry

theorem rankBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    rankBag (forkWith forward r x y) = {r} + rankBag x + rankBag y := by
  sorry

theorem leafBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    leafBag (forkWith forward r x y) = leafBag x + leafBag y := by
  sorry

theorem lca_comm {α : Type*} [DecidableEq α] (a b : α) (t : Shape α) :
    lca a b t = lca b a t := by
  sorry

theorem nni_oriented_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  sorry

theorem nni_oriented_pair_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  sorry

theorem clock_path_append {N p q : ℕ} {u v w : Profile}
    (hp : ClockPath N u v p) (hq : ClockPath N v w q) :
    ClockPath N u w (p + q) := by
  sorry

theorem suffix_clock_valid {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (k : ℕ) :
    ClockValid N (suffix N k u v) := by
  sorry

theorem suffix_block {N k : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (hk : k < N) :
    ClockPath N (suffix N (k + 1) u v) (suffix N k u v) (v k - u k) := by
  sorry

theorem suffix_path {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) :
    ClockPath N u (suffix N 0 u v)
      (∑ j ∈ Finset.range N, (v j - u j)) := by
  sorry

theorem gap_compression {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (k s : ℕ) :
    sweep k s (raised k u) = raised (k + s) u ∧
    sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) ∧
    ClockPath N (raised k u)
      (suffix N 0 (raised k u) (raised (k + s) u))
      (sweepCharge N k s (raised k u)) := by
  sorry

theorem clock_path_timed_end {α : Type*} {N k : ℕ} {u v : Profile}
    (p : ClockPath N u v k) (hu : ClockValid N u)
    (t : Shape α) (ht : Ranked N t) : Timed v t := by
  sorry

theorem leaves_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α) :
    leaves (plug c t) = leaves t ∪ outside c := by
  sorry

theorem lca_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α)
    {a b : α} (ha : a ∈ leaves t) (hb : b ∈ leaves t)
    (hao : a ∉ outside c) (hbo : b ∉ outside c) :
    lca a b (plug c t) = lca a b t := by
  sorry

theorem crossing_actual {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j k : ℕ} (h : Crossing a b s j t k) :
    j = k + 1 ∧ lca a b s = some j ∧ lca a b t = some k := by
  sorry

theorem crossing_run_count {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j i c : ℕ} (h : CrossingRun a b s j t i c) :
    j = i + c := by
  sorry

theorem actual_crossing_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N) :
    c ≤ N - (i + 1) := by
  sorry

theorem pull_event_cost {lo hi : ℕ} (h : lo < hi) :
    (hi - (lo + 1)) + 1 = hi - lo := by
  sorry

theorem actual_phase_block_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c up down : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N)
    (hu : up ≤ N - i) (hd : down ≤ c + 1) :
    up + down + c ≤ phaseBudget N i := by
  sorry

theorem clock_spacing {N : ℕ} {u : Profile} (hu : ClockValid N u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    u i + (j - i) ≤ u j := by
  sorry

theorem source_push_eq {N k : ℕ} {u : Profile} (hu : ClockValid N u)
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sourcePush k u j = clearOne k u j := by
  sorry

theorem clock_baseline {N : ℕ} {u : Profile} (hu : ClockValid N u) :
    ∀ j, j < N → j + 1 ≤ u j := by
  sorry

theorem target_room {N : ℕ} {r : Profile} (hr : ClockValid N r)
    {m i : ℕ} (hi : i < N) (top : ∀ j, j < N → r j ≤ m) :
    r i + (N - i) ≤ m + 1 := by
  sorry

theorem sweep_on_domain {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sweep k s u j = raised (k + s) u j := by
  sorry

theorem down_steps_closed (i d : ℕ) (u : Profile) :
    downSteps i d u = Function.update u i (u i - d) := by
  sorry

theorem general_gap_cost {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    sweepCharge N k s u =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - u j) := by
  sorry

theorem compile_event {α : Type*} (N : ℕ) (e : Event α) (st : State α)
    (ready : GoodEvent N e st) :
    sourceApply N e st = compiledApply N e st ∧
      sourceCost N e st = compiledCost N e st := by
  sorry

theorem compiled_script_exact {α : Type*} {N : ℕ}
    {es : List (Event α)} {st : State α} (ready : SourceReady N es st) :
    runCompiled N es st = runSource N es st := by
  sorry

theorem compiled_distance_transfer {α : Type*} {N d : ℕ}
    {es : List (Event α)} {st goal : State α}
    (ready : SourceReady N es st)
    (source_theorem : runSource N es st = (goal, d)) :
    runCompiled N es st = (goal, d) := by
  sorry

theorem ranks_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    ranks (mapRanks f t) = (ranks t).image f := by
  sorry

theorem bags_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    rankBag (mapRanks f t) = (rankBag t).map f ∧
    leafBag (mapRanks f t) = leafBag t := by
  sorry

theorem unique_mapRanks {α : Type*} (f : ℕ → ℕ)
    (hf : Function.Injective f) (t : Shape α) (h : Unique t) :
    Unique (mapRanks f t) := by
  sorry

theorem ranked_subtree {α : Type*} {N : ℕ} {s t : Shape α}
    (h : Subtree s t) (ht : Ranked N t) : Ranked N s := by
  sorry

theorem ranks_below_root {α : Type*} {N i : ℕ} (t : Shape α)
    (ht : Ranked N t) (small : RootBelow i t) :
    ∀ q ∈ ranks t, q < i := by
  sorry

theorem ranked_mapRanks {α : Type*} {N : ℕ} (f : ℕ → ℕ)
    (bound : ∀ q, q < N → f q < N) (t : Shape α)
    (ht : Ranked N t)
    (order : ∀ r x y, Subtree (.fork r x y) t →
      ∀ q ∈ ranks x ∪ ranks y, f q < f r) :
    Ranked N (mapRanks f t) := by
  sorry

theorem swap_bound {N i q : ℕ} (hi : i + 1 < N) (hq : q < N) :
    Equiv.swap i (i + 1) q < N := by
  sorry

theorem swap_strict {i q r : ℕ} (hqr : q < r)
    (excluded : ¬(q = i ∧ r = i + 1)) :
    Equiv.swap i (i + 1) q < Equiv.swap i (i + 1) r := by
  sorry

theorem rank_swap_ranked {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    Ranked N (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem no_child_rank_certificate {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t)
    (nochild : ∀ x y z,
      ¬Subtree (.fork (i + 1) (.fork i x y) z) t ∧
      ¬Subtree (.fork (i + 1) z (.fork i x y)) t) :
    ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y := by
  sorry

theorem rank_swap_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem rank_swap_event {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y)
    (unit : u (i + 1) = u i + 1) :
    TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem mem_rankBag {α : Type*} (q : ℕ) (t : Shape α) :
    q ∈ rankBag t ↔ q ∈ ranks t := by
  sorry

theorem unique_children {α : Type*} {r : ℕ} {x y : Shape α}
    (h : Unique (.fork r x y)) : Unique x ∧ Unique y := by
  sorry

theorem nni_rank_absent {α : Type*} {i : ℕ} {x y z : Shape α}
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    i ∉ ranks z := by
  sorry

theorem nni_ranks {α : Type*} (i : ℕ) (x y z : Shape α) :
    ranks (.fork (i + 1) (.fork i x y) z) =
      ranks (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem ranks_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (h : ranks s = ranks t) : ranks (plug c s) = ranks (plug c t) := by
  sorry

theorem bags_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (hr : rankBag s = rankBag t) (hl : leafBag s = leafBag t) :
    rankBag (plug c s) = rankBag (plug c t) ∧
    leafBag (plug c s) = leafBag (plug c t) := by
  sorry

theorem ranked_plug_inner {α : Type*} {N : ℕ} (c : Context α)
    (s : Shape α) (h : Ranked N (plug c s)) : Ranked N s := by
  sorry

theorem unique_plug_inner {α : Type*} (c : Context α) (s : Shape α)
    (h : Unique (plug c s)) : Unique s := by
  sorry

theorem ranked_plug_replace {α : Type*} {N : ℕ} (c : Context α)
    {s t : Shape α} (ht : Ranked N t) (hr : ranks s = ranks t)
    (h : Ranked N (plug c s)) : Ranked N (plug c t) := by
  sorry

theorem nni_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (c : Context α) (x y z : Shape α)
    (h : DCTValid N u (plug c (.fork (i + 1) (.fork i x y) z))) :
    DCTValid N u (plug c (.fork (i + 1) (.fork i x z) y)) := by
  sorry

theorem ranks_subset_plug {α : Type*} (c : Context α) (s : Shape α) :
    ranks s ⊆ ranks (plug c s) := by
  sorry

theorem nni_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (c : Context α) {s x y z : Shape α} (small : RootBelow i s)
    (ht : Ranked N (plug c (.fork (i + 1) (.fork i x y) z)))
    (h : Subtree s (plug c (.fork (i + 1) (.fork i x y) z))) :
    Subtree s (plug c (.fork (i + 1) (.fork i x z) y)) := by
  sorry

theorem lca_rank_mem {α : Type*} [DecidableEq α] (a b : α)
    (t : Shape α) {r : ℕ} (h : lca a b t = some r) : r ∈ ranks t := by
  sorry

theorem ranked_rank_bound {α : Type*} {N : ℕ} (t : Shape α)
    (ht : Ranked N t) {r : ℕ} (h : r ∈ ranks t) : r < N := by
  sorry

theorem ranked_fork_swap {α : Type*} (N r : ℕ) (x y : Shape α) :
    Ranked N (.fork r x y) ↔ Ranked N (.fork r y x) := by
  sorry

theorem ranked_forkWith_iff {α : Type*} (forward : Bool) (N r : ℕ)
    (x y : Shape α) :
    Ranked N (forkWith forward r x y) ↔ Ranked N (.fork r x y) := by
  sorry

theorem nni_oriented_ranked {α : Type*} {N i : ℕ} (outer inner : Bool)
    {x y z : Shape α}
    (h : Ranked N (forkWith outer (i + 1) (forkWith inner i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_bags {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    rankBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      rankBag (forkWith outer (i + 1) (forkWith inner i x z) y) ∧
    leafBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      leafBag (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_ranks {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    ranks (forkWith outer (i + 1) (forkWith inner i x y) z) =
      ranks (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (outer inner : Bool) (c : Context α) (x y z : Shape α)
    (h : DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  sorry

theorem lower_subtree_fork_iff {α : Type*} {i r : ℕ}
    {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (.fork r x y) ↔ Subtree s x ∨ Subtree s y := by
  sorry

theorem lower_subtree_forkWith_iff {α : Type*} {i r : ℕ}
    (forward : Bool) {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (forkWith forward r x y) ↔ Subtree s x ∨ Subtree s y := by
  sorry

theorem nni_oriented_preserves_lower_subtree {α : Type*} {i : ℕ}
    (outer inner : Bool) {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (forkWith outer (i + 1) (forkWith inner i x y) z)) :
    Subtree s (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (outer inner : Bool) (c : Context α) {s x y z : Shape α}
    (small : RootBelow i s)
    (ht : Ranked N (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)))
    (h : Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  sorry

theorem crossing_preserves_dct_valid {α : Type*} [DecidableEq α]
    {N : ℕ} {u : Profile} {a b : α} {s t : Shape α} {j k : ℕ}
    (cross : Crossing a b s j t k) (valid : DCTValid N u s) :
    DCTValid N u t := by
  sorry

theorem tail_clock_valid {N p : ℕ} {u : Profile} (hu : ClockValid N u) :
    ClockValid (N - p) (tailProfile p u) := by
  sorry

theorem suffix_baseline {N p k : ℕ} {u : Profile} (hu : ClockValid N u)
    (start : k ≤ u p) :
    ∀ j, j < N - p → k + j ≤ u (p + j) := by
  sorry

theorem offset_raised_ge (N p r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ offsetRaised N p r u j := by
  sorry

theorem offset_raised_prefix {N p r j : ℕ} (u : Profile) (hj : j < p) :
    offsetRaised N p r u j = u j := by
  sorry

theorem offset_raised_clock_valid {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (p r : ℕ) :
    ClockValid N (offsetRaised N p r u) := by
  sorry

theorem splice_cost {N p : ℕ} (hp : p ≤ N) (u v : Profile) :
    (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      ∑ j ∈ Finset.range (N - p), (v j - u (p + j)) := by
  sorry

theorem offset_raised_path {N p r : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N) :
    ClockPath N u (offsetRaised N p r u)
      (∑ j ∈ Finset.range (N - p),
        (raised r (tailProfile p u) j - tailProfile p u j)) := by
  sorry

theorem suffix_gap_compression {N p k s : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N)
    (lower : ∀ j, j < N - p → k + j ≤ u (p + j)) :
    splice N p u (sweep k s (tailProfile p u)) = offsetRaised N p (k + s) u ∧
    sweepCharge (N - p) k s (tailProfile p u) =
      (∑ j ∈ Finset.range (N - p),
        (raised (k + s) (tailProfile p u) j - tailProfile p u j)) ∧
    ClockPath N u (offsetRaised N p (k + s) u)
      (sweepCharge (N - p) k s (tailProfile p u)) := by
  sorry

theorem offset_raised_height {N p r m : ℕ} {u : Profile}
    (bound : ∀ j, j < N → u j ≤ m) (room : r + (N - p) ≤ m + 1) :
    ∀ j, j < N → offsetRaised N p r u j ≤ m := by
  sorry

theorem clock_path_dct_valid {α : Type*} {N k : ℕ} {u v : Profile}
    {t : Shape α} (path : ClockPath N u v k) (valid : DCTValid N u t) :
    DCTValid N v t := by
  sorry

theorem lower_clock_valid {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockValid N (Function.update u i r) := by
  sorry

theorem lower_clock_path {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i < N) (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockPath N u (Function.update u i r) (u i - r) := by
  sorry

theorem predecessor_pull {N i : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i + 1 < N) :
    ClockPath N u (Function.update u (i + 1) (u i + 1))
      (u (i + 1) - (u i + 1)) ∧
    (Function.update u (i + 1) (u i + 1)) (i + 1) =
      (Function.update u (i + 1) (u i + 1)) i + 1 := by
  sorry

end CompressedDCT
