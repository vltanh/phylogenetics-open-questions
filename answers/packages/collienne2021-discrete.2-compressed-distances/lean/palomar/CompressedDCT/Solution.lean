import Mathlib

/-! Standalone proof replay: no Challenge or library import.
Generated from the same definitions and all source-reviewed proof modules.
Execution evidence is recorded in VERIFICATION.md; generation checks source consistency. -/

/- Source module: Defs.lean -/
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

/- Source module: Core.lean -/
namespace CompressedDCT

/-- Stable clearing of one absent time acts coordinatewise. -/
theorem clear_raised (k : ℕ) (u : Profile) :
    clearOne k (raised k u) = raised (k + 1) u := by
  funext j
  unfold clearOne raised
  by_cases h : u j ≤ k + j
  · simp only [max_eq_right h, ↓reduceIte]
    have h' : u j ≤ k + 1 + j := by omega
    rw [max_eq_right h']
    omega
  · have h' : k + j < u j := by omega
    rw [max_eq_left (Nat.le_of_lt h')]
    rw [if_neg (by omega), max_eq_left (by omega)]

/-- Arbitrarily long empty intervals are handled by one max operation per node. -/
theorem sweep_raised (k s : ℕ) (u : Profile) :
    sweep k s (raised k u) = raised (k + s) u := by
  induction s with
  | zero => simp [sweep]
  | succ s ih =>
      simp only [sweep, ih, clear_raised]
      congr 1 <;> omega

/-- The initial raising is the identity when lower ranks are already clear. -/
theorem raised_eq_self {k N : ℕ} {u : Profile}
    (h : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → raised k u j = u j := by
  intro j hj
  exact max_eq_left (h j hj)

theorem raised_monotone (r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ raised r u j := le_max_left _ _

/-- Strict order of actual internal-node times is preserved. -/
theorem raised_clock_valid {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (r : ℕ) : ClockValid N (raised r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (le_max_left _ _)
  · intro i j hij hj
    have h := hu.2 i j hij hj
    have hri : r + i < r + j := by omega
    exact max_lt_max h hri

/-- A cleared profile has exactly its occupied prefix at the next target gap. -/
theorem occupied_prefix {N k : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j)
    (spacing : ∀ i j, i ≤ j → j < N → u i + (j - i) ≤ u j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) (hat : u j = k + j) :
    u i = k + i := by
  have hi : i < N := by omega
  have h1 := lower i hi
  have h2 := spacing i j hij hj
  omega

/-- Every unit push contributes one for each moved internal node. -/
theorem clear_mass (N k : ℕ) (u : Profile) :
    mass N (clearOne k u) = mass N u + charge N k u := by
  unfold mass charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [clearOne]
  split_ifs <;> omega

/-- The source's unit-by-unit gap cost telescopes, with no numerical approximation. -/
theorem sweep_mass (N k s : ℕ) (u : Profile) :
    mass N (sweep k s u) = mass N u + sweepCharge N k s u := by
  induction s with
  | zero => simp [sweep, sweepCharge]
  | succ s ih =>
      simp only [sweep, sweepCharge, clear_mass, ih]
      omega

/-- The exact gap cost is the sum of the timestamp increments. -/
theorem raised_cost (N r : ℕ) (u : Profile) :
    (∑ j ∈ Finset.range N, (raised r u j - u j)) + mass N u =
      mass N (raised r u) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact Nat.sub_add_cancel (raised_monotone r u j)

/-- Finite-height inputs stay inside DCT_m during stable clearing. -/
theorem raised_height_bound {N m r : ℕ} {u : Profile}
    (hu : ∀ j, j < N → u j ≤ m)
    (room : r + N ≤ m + 1) :
    ∀ j, j < N → raised r u j ≤ m := by
  intro j hj
  apply max_le (hu j hj)
  omega

/-- Internal ranks faithfully carry actual raw rooted-tree timestamps. -/
theorem clock_gives_timed {α : Type*} {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (t : Shape α) (ht : Ranked N t) : Timed u t := by
  induction t with
  | leaf a => trivial
  | fork r a b iha ihb =>
      rcases ht with ⟨hr, ha, hb, hlt⟩
      refine ⟨hu.1 r hr, iha ha, ihb hb, ?_⟩
      intro q hq
      exact hu.2 q r (hlt q hq) hr

/-- Interpolating one node between two valid clock assignments stays valid. -/
theorem update_between {N i a b c : ℕ} {u : Profile}
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    ClockValid N (Function.update u i c) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      have h := ha.1 i hj
      simp only [Function.update_self] at h ⊢
      omega
    · simpa [Function.update, e] using ha.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hb.2 i k hjk hk
      simp only [Function.update_self, Function.update_of_ne ek] at h ⊢
      omega
    · by_cases ek : k = i
      · subst k
        have h := ha.2 j i hjk hk
        simp only [Function.update_self, Function.update_of_ne ej] at h ⊢
        omega
      · simpa [Function.update, ej, ek] using ha.2 j k hjk hk

/-- One arbitrarily long legal upward block expands to exactly d unit moves. -/
theorem length_block_up {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i a) (Function.update u i (a + d)) d := by
  induction d with
  | zero => simpa using ClockPath.refl (N := N) (Function.update u i a)
  | succ d ih =>
      have hm : ClockValid N (Function.update u i (a + d)) :=
        update_between ha hb (by omega) (by omega)
      apply ClockPath.snoc (ih hm)
      refine ⟨hm, hb, i, hi, Or.inl ?_⟩
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self]
        omega
      · simp [Function.update, e]

/-- Reverse a valid clock path, preserving its length. -/
theorem clock_path_reverse {N k : ℕ} {u v : Profile}
    (h : ClockPath N u v k) : ClockPath N v u k := by
  have append : ∀ {a b c : Profile} {p q : ℕ},
      ClockPath N a b p → ClockPath N b c q → ClockPath N a c (p + q) := by
    intro a b c p q hp hq
    induction hq with
    | refl => simpa using hp
    | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs
  induction h with
  | refl => exact ClockPath.refl _
  | @snoc v w k h hs ih =>
      rcases hs with ⟨hv, hw, i, hi, hc⟩
      have reverse : ClockStep N w v := ⟨hw, hv, i, hi, hc.symm⟩
      have first : ClockPath N w v 1 := ClockPath.snoc (ClockPath.refl w) reverse
      simpa [Nat.add_comm] using append first ih

/-- Lowering across an empty interval has an exact legal unit-move expansion. -/
theorem length_block_down {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i (a + d)) (Function.update u i a) d :=
  clock_path_reverse (length_block_up hi ha hb)

/-- Two child-clade representatives identify every common ancestor exactly. -/
theorem two_representatives {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (lam : Laminar F)
    {A B D : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F)
    (hab : Disjoint A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a ∈ D ∧ b ∈ D) ↔ A ∪ B ⊆ D := by
  constructor
  · rintro ⟨haD, hbD⟩
    have hAD : A ⊆ D := by
      rcases lam A hA D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) (h hbD) hb)
      · exact False.elim ((Finset.disjoint_left.mp h) ha haD)
    have hBD : B ⊆ D := by
      rcases lam B hB D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) ha (h haD))
      · exact False.elim ((Finset.disjoint_left.mp h) hb hbD)
    exact Finset.union_subset hAD hBD
  · intro h
    exact ⟨h (Finset.mem_union_left _ ha), h (Finset.mem_union_right _ hb)⟩

/-- Crossing an occupied rank decreases the active MRCA rank by one. -/
theorem crossing_bound (i j : ℕ) (h : i < j) :
    j - 1 - i < j - i := by omega

/-- A strict descent can cross each unprocessed occupied rank at most once. -/
theorem descent_length_bound {N i : ℕ} {xs : List ℕ}
    (h : DescentRanks N i xs) : xs.length ≤ N - (i + 1) := by
  have hn : xs.Nodup := h.1.imp (by intro a b hlt; omega)
  have hs : xs.toFinset ⊆ Finset.Ico (i + 1) N := by
    intro j hj
    have hj' := h.2 j (List.mem_toFinset.mp hj)
    simp only [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup hn] using hc

/-- A compact phase needs at most the stated number of blocks. -/
theorem phase_block_bound {N i up down cross : ℕ}
    (hi : i < N) (hu : up ≤ N - i)
    (hc : cross ≤ N - (i + 1)) (hd : down ≤ cross + 1) :
    up + down + cross ≤ phaseBudget N i := by
  unfold phaseBudget
  omega

/-- Quadratic bound for all phases, without a dependence on clock height. -/
theorem total_block_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, phaseBudget N i) ≤ 2 * N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h : (∑ i ∈ Finset.range (N + 1), phaseBudget (N + 1) i) =
          (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N + 2 := by
        rw [Finset.sum_range_succ]
        have hs : (∑ i ∈ Finset.range N, phaseBudget (N + 1) i) =
            (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N := by
          calc
            _ = ∑ i ∈ Finset.range N, (phaseBudget N i + 3) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_range.mp hi
              unfold phaseBudget
              omega
            _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
        rw [hs]
        simp [phaseBudget]
      rw [h]
      nlinarith

end CompressedDCT

/- Source module: Topology.lean -/
namespace CompressedDCT

/-- Relabelling ranks cannot change a leaf cluster. -/
theorem leaves_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ) (t : Shape α) :
    leaves (mapRanks f t) = leaves t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy => simp [mapRanks, leaves, ihx, ihy]

/-- The two-leaf MRCA is equivariant under every rank relabelling. -/
theorem lca_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ)
    (a b : α) (t : Shape α) :
    lca a b (mapRanks f t) = Option.map f (lca a b t) := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy =>
      simp only [mapRanks, lca, leaves_mapRanks]
      split_ifs <;> simp [ihx, ihy]

/-- A rank exchange with the predecessor lowers the actual MRCA rank by one. -/
theorem rank_crossing_lca {α : Type*} [DecidableEq α]
    {i : ℕ} {a b : α} {t : Shape α} (h : lca a b t = some (i + 1)) :
    lca a b (mapRanks (Equiv.swap i (i + 1)) t) = some i := by
  rw [lca_mapRanks, h]
  simp

/-- Adjacent NNI retains the exact multisets of internal ranks and leaves. -/
theorem nni_bags {α : Type*} (i : ℕ) (x y z : Shape α) :
    rankBag (.fork (i + 1) (.fork i x y) z) =
      rankBag (.fork (i + 1) (.fork i x z) y) ∧
    leafBag (.fork (i + 1) (.fork i x y) z) =
      leafBag (.fork (i + 1) (.fork i x z) y) := by
  constructor <;> simp [rankBag, leafBag, add_assoc, add_comm, add_left_comm]

/-- Uniqueness of both vertex ranks and taxon labels is preserved by NNI. -/
theorem nni_unique {α : Type*} (i : ℕ) (x y z : Shape α)
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    Unique (.fork (i + 1) (.fork i x z) y) := by
  rcases nni_bags i x y z with ⟨hr, hl⟩
  unfold Unique at h ⊢
  rw [← hr, ← hl]
  exact h

/-- The adjacent-rank condition makes the swapped subtree young enough. -/
theorem nni_ranked {α : Type*} {N i : ℕ} {x y z : Shape α}
    (h : Ranked N (.fork (i + 1) (.fork i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (.fork (i + 1) (.fork i x z) y) := by
  rcases h with ⟨hip, hxy, hz, hall⟩
  rcases hxy with ⟨hi, hx, hy, hlow⟩
  refine ⟨hip, ⟨hi, hx, hz, ?_⟩, hy, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hqx | hqz
    · exact hlow q (Finset.mem_union_left _ hqx)
    · have hq' := hall q (Finset.mem_union_right _ hqz)
      have hne : q ≠ i := by intro e; subst q; exact notin hqz
      omega
  · intro q hq
    rcases Finset.mem_union.mp hq with hqxz | hqy
    · simp only [ranks, Finset.mem_insert, Finset.mem_union] at hqxz
      rcases hqxz with rfl | hqx | hqz
      · omega
      · have hh := hlow q (Finset.mem_union_left _ hqx)
        omega
      · exact hall q (Finset.mem_union_right _ hqz)
    · have hh := hlow q (Finset.mem_union_right _ hqy)
      omega

/-- The actual local NNI lowers the two-representative MRCA from i+1 to i. -/
theorem nni_crossing_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (.fork (i + 1) (.fork i x y) z) = some (i + 1) ∧
    lca a b (.fork (i + 1) (.fork i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  constructor <;> simp [lca, leaves, ha, hb, hbx, hby, haz]

/-- Every already-fixed subtree lies below the crossed rank and survives NNI. -/
theorem nni_preserves_lower_subtree {α : Type*} {i : ℕ}
    {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (.fork (i + 1) (.fork i x y) z)) :
    Subtree s (.fork (i + 1) (.fork i x z) y) := by
  cases h with
  | here => simp [RootBelow] at small
  | left h =>
      cases h with
      | here => simp [RootBelow] at small
      | left h => exact Subtree.left (Subtree.left h)
      | right h => exact Subtree.right h
  | right h => exact Subtree.left (Subtree.right h)

/-- A fixed subtree is carried into the relabelled tree. -/
theorem subtree_mapRanks {α : Type*} (f : ℕ → ℕ) {s t : Shape α}
    (h : Subtree s t) : Subtree (mapRanks f s) (mapRanks f t) := by
  induction h with
  | here => exact Subtree.here
  | left h ih => exact Subtree.left ih
  | right h ih => exact Subtree.right ih

/-- A relabelling that fixes every internal rank fixes the raw subtree. -/
theorem mapRanks_fixed {α : Type*} (f : ℕ → ℕ) (t : Shape α)
    (h : ∀ q ∈ ranks t, f q = q) : mapRanks f t = t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy =>
      have hr : f r = r := h r (by simp [ranks])
      have hx : mapRanks f x = x := ihx (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hq))
      have hy : mapRanks f y = y := ihy (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hq))
      simp [mapRanks, hr, hx, hy]

/-- A rank crossing preserves every fixed subtree below its predecessor. -/
theorem rank_preserves_lower_subtree {α : Type*} {i : ℕ} {s t : Shape α}
    (small : ∀ q ∈ ranks s, q < i) (h : Subtree s t) :
    Subtree s (mapRanks (Equiv.swap i (i + 1)) t) := by
  have hs : mapRanks (Equiv.swap i (i + 1)) s = s := by
    apply mapRanks_fixed
    intro q hq
    have hlt := small q hq
    have hqi : q ≠ i := by omega
    have hqip : q ≠ i + 1 := by omega
    simp [Equiv.swap_apply_def, hqi, hqip]
  simpa [hs] using subtree_mapRanks (Equiv.swap i (i + 1)) h

theorem leaves_forkWith {α : Type*} [DecidableEq α]
    (forward : Bool) (r : ℕ) (x y : Shape α) :
    leaves (forkWith forward r x y) = leaves x ∪ leaves y := by
  cases forward <;> simp [forkWith, leaves, Finset.union_comm]

theorem ranks_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    ranks (forkWith forward r x y) = insert r (ranks x ∪ ranks y) := by
  cases forward <;> simp [forkWith, ranks, Finset.union_comm]

theorem rankBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    rankBag (forkWith forward r x y) = {r} + rankBag x + rankBag y := by
  cases forward <;> simp [forkWith, rankBag, add_assoc, add_comm, add_left_comm]

theorem leafBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    leafBag (forkWith forward r x y) = leafBag x + leafBag y := by
  cases forward <;> simp [forkWith, leafBag, add_comm]

theorem lca_comm {α : Type*} [DecidableEq α] (a b : α) (t : Shape α) :
    lca a b t = lca b a t := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy => simp only [lca, and_comm, ihx, ihy]

/-- All four raw outer/inner child orders have the stated local MRCA change. -/
theorem nni_oriented_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  cases outer <;> cases inner <;>
    simp [forkWith, lca, leaves, ha, hb, hbx, hby, haz]

/-- Representative direction is independent of either raw child order. -/
theorem nni_oriented_pair_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact nni_oriented_lca i outer inner x y z ha hb hxz hyz
  · rcases nni_oriented_lca i outer inner x y z hb ha hxz hyz with ⟨h0, h1⟩
    exact ⟨(lca_comm a b _).trans h0, (lca_comm a b _).trans h1⟩

end CompressedDCT

/- Source module: GapPaths.lean -/
namespace CompressedDCT

theorem clock_path_append {N p q : ℕ} {u v w : Profile}
    (hp : ClockPath N u v p) (hq : ClockPath N v w q) :
    ClockPath N u w (p + q) := by
  induction hq with
  | refl => simpa using hp
  | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs

/-- Every intermediate high-to-low update is itself a valid raw-tree clock. -/
theorem suffix_clock_valid {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (k : ℕ) :
    ClockValid N (suffix N k u v) := by
  constructor
  · intro j hj
    by_cases hkj : k ≤ j
    · simpa [suffix, hkj, hj] using hv.1 j hj
    · simpa [suffix, hkj, hj] using hu.1 j hj
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hki : k ≤ i
    · have hkj : k ≤ j := by omega
      simpa [suffix, hki, hkj, hi, hj] using hv.2 i j hij hj
    · by_cases hkj : k ≤ j
      · have h := lt_of_lt_of_le (hu.2 i j hij hj) (inc j hj)
        simpa [suffix, hki, hkj, hi, hj] using h
      · simpa [suffix, hki, hkj, hi, hj] using hu.2 i j hij hj

/-- Each high-to-low gap block has exactly the required unit expansion. -/
theorem suffix_block {N k : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (hk : k < N) :
    ClockPath N (suffix N (k + 1) u v) (suffix N k u v) (v k - u k) := by
  let w := suffix N (k + 1) u v
  have hstart : Function.update w k (u k) = w := by
    funext j
    by_cases e : j = k
    · subst j
      simp [w, suffix]
    · simp [Function.update, e]
  have hfinish : Function.update w k (u k + (v k - u k)) = suffix N k u v := by
    funext j
    by_cases e : j = k
    · subst j
      simp [suffix, hk, Nat.add_sub_of_le (inc k hk)]
    · have iff : (k + 1 ≤ j ∧ j < N) ↔ (k ≤ j ∧ j < N) := by omega
      simp only [Function.update_of_ne e, w, suffix]
      simp only [iff]
  have ha : ClockValid N (Function.update w k (u k)) := by
    rw [hstart]
    exact suffix_clock_valid hu hv inc (k + 1)
  have hb : ClockValid N (Function.update w k (u k + (v k - u k))) := by
    rw [hfinish]
    exact suffix_clock_valid hu hv inc k
  simpa [hstart, hfinish] using length_block_up hk ha hb

/-- The stable push on a full arbitrary-size tree has a legal path of exact L1 cost. -/
theorem suffix_path {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) :
    ClockPath N u (suffix N 0 u v)
      (∑ j ∈ Finset.range N, (v j - u j)) := by
  have h : ∀ k, k ≤ N →
      ClockPath N (suffix N k u v) (suffix N 0 u v)
        (∑ j ∈ Finset.range k, (v j - u j)) := by
    intro k
    induction k with
    | zero => intro hk; simpa using ClockPath.refl (N := N) (suffix N 0 u v)
    | succ k ih =>
        intro hk
        have hk' : k < N := by omega
        have p := suffix_block hu hv inc hk'
        have q := ih (by omega)
        have pq := clock_path_append p q
        simpa [Finset.sum_range_succ, Nat.add_comm] using pq
  have hstart : suffix N N u v = u := by
    funext j
    simp only [suffix]
    rw [if_neg (by omega)]
  simpa [hstart] using h N (le_refl N)

/-- Gap compression preserves the source's endpoint and its exact unit cost,
and constructs an honest path of raw-tree clock changes. -/
theorem gap_compression {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (k s : ℕ) :
    sweep k s (raised k u) = raised (k + s) u ∧
    sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) ∧
    ClockPath N (raised k u)
      (suffix N 0 (raised k u) (raised (k + s) u))
      (sweepCharge N k s (raised k u)) := by
  have hstate := sweep_raised k s u
  have inc : ∀ j, j < N → raised k u j ≤ raised (k + s) u j := by
    intro j hj
    unfold raised
    exact max_le_max (le_refl _) (by omega)
  have hmass := sweep_mass N k s (raised k u)
  rw [hstate] at hmass
  have hdiff : (∑ j ∈ Finset.range N,
      (raised (k + s) u j - raised k u j)) + mass N (raised k u) =
      mass N (raised (k + s) u) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (inc j (Finset.mem_range.mp hj))
  have hcost : sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) := by omega
  refine ⟨hstate, hcost, ?_⟩
  rw [hcost]
  exact suffix_path (raised_clock_valid hu k) (raised_clock_valid hu (k + s)) inc

/-- Raw-tree legality is inherited at every vertex of every clock path. -/
theorem clock_path_timed_end {α : Type*} {N k : ℕ} {u v : Profile}
    (p : ClockPath N u v k) (hu : ClockValid N u)
    (t : Shape α) (ht : Ranked N t) : Timed v t := by
  cases p with
  | refl => exact clock_gives_timed hu t ht
  | snoc p h => exact clock_gives_timed h.2.1 t ht

end CompressedDCT

/- Source module: Runs.lean -/
namespace CompressedDCT

theorem leaves_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α) :
    leaves (plug c t) = leaves t ∪ outside c := by
  induction c with
  | hole => simp [plug, outside]
  | left r c y ih => simp [plug, outside, leaves, ih, Finset.union_assoc]
  | right r x c ih =>
      simp [plug, outside, leaves, ih, Finset.union_assoc,
        Finset.union_comm, Finset.union_left_comm]

/-- Local MRCA statements lift to the full raw tree around the changed edge. -/
theorem lca_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α)
    {a b : α} (ha : a ∈ leaves t) (hb : b ∈ leaves t)
    (hao : a ∉ outside c) (hbo : b ∉ outside c) :
    lca a b (plug c t) = lca a b t := by
  induction c with
  | hole => rfl
  | left r c y ih =>
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_left _ h
      simp only [plug, lca]
      rw [if_pos (show a ∈ leaves (plug c t) ∧ b ∈ leaves (plug c t) from ⟨ha', hb'⟩)]
      exact ih hao' hbo'
  | right r x c ih =>
      have hax : a ∉ leaves x := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_right _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_right _ h
      simp only [plug, lca]
      rw [if_neg (by tauto : ¬(a ∈ leaves x ∧ b ∈ leaves x))]
      rw [if_pos (show a ∈ leaves (plug c t) ∧ b ∈ leaves (plug c t) from ⟨ha', hb'⟩)]
      exact ih hao' hbo'

/-- Every actual crossing, at any depth of a raw tree, drops the MRCA rank by one. -/
theorem crossing_actual {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j k : ℕ} (h : Crossing a b s j t k) :
    j = k + 1 ∧ lca a b s = some j ∧ lca a b t = some k := by
  cases h with
  | rank k t hat noedge => exact ⟨rfl, hat, rank_crossing_lca hat⟩
  | nni k c x y z ha hb hxz hyz hao hbo =>
      have hlocal := nni_crossing_lca k x y z ha hb hxz hyz
      have ha0 : a ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, ha]
      have hb0 : b ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, hb]
      have ha1 : a ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, ha]
      have hb1 : b ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, hb]
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩
  | oriented k outer inner c x y z pair hxz hyz hao hbo =>
      have hlocal := nni_oriented_pair_lca k outer inner x y z pair hxz hyz
      have ha0 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ha
      have hb0 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inr hb
        · exact Or.inl (Or.inl hb)
      have ha1 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ha)
      have hb1 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl hb)
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩

/-- The crossing count is derived from raw topology updates, not assumed. -/
theorem crossing_run_count {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j i c : ℕ} (h : CrossingRun a b s j t i c) :
    j = i + c := by
  induction h with
  | refl => omega
  | step he hr ih =>
      have hh := (crossing_actual he).1
      omega

/-- At most N-1-i events occur in phase i on a tree with N internal nodes. -/
theorem actual_crossing_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N) :
    c ≤ N - (i + 1) := by
  have hc := crossing_run_count h
  omega

/-- A gap jump followed by its occupied-rank crossing has exact MRCA-time cost. -/
theorem pull_event_cost {lo hi : ℕ} (h : lo < hi) :
    (hi - (lo + 1)) + 1 = hi - lo := by omega

/-- The full phase bound follows for an actual raw-tree crossing run. -/
theorem actual_phase_block_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c up down : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N)
    (hu : up ≤ N - i) (hd : down ≤ c + 1) :
    up + down + c ≤ phaseBudget N i := by
  have hc := actual_crossing_bound h hj
  have hij := crossing_run_count h
  exact phase_block_bound (by omega) hu hc hd

end CompressedDCT

/- Source module: SourceBridge.lean -/
namespace CompressedDCT

/-- Strict integer ordering gives a quantitative spacing bound. -/
theorem clock_spacing {N : ℕ} {u : Profile} (hu : ClockValid N u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    u i + (j - i) ≤ u j := by
  have h : ∀ d, i + d < N → u i + d ≤ u (i + d) := by
    intro d
    induction d with
    | zero => intro h; simp
    | succ d ih =>
        intro hlast
        have hprev : i + d < N := by omega
        have h1 := ih hprev
        have h2 := hu.2 (i + d) (i + (d + 1)) (by omega) hlast
        omega
  have eq : i + (j - i) = j := by omega
  simpa only [eq] using h (j - i) (by omega)

/-- The coordinate formula is exactly the source's consecutive-block push. -/
theorem source_push_eq {N k : ℕ} {u : Profile} (hu : ClockValid N u)
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sourcePush k u j = clearOne k u j := by
  intro j hj
  have iff : (∀ i ≤ j, u i = k + i) ↔ u j = k + j := by
    constructor
    · intro h; exact h j (le_refl j)
    · intro h i hij
      exact occupied_prefix lower (fun i j hij hj => clock_spacing hu hij hj) hij hj h
  simp only [sourcePush, clearOne, iff]

/-- A valid source profile always begins above its zero-based internal rank. -/
theorem clock_baseline {N : ℕ} {u : Profile} (hu : ClockValid N u) :
    ∀ j, j < N → j + 1 ≤ u j := by
  intro j hj
  have hN : 0 < N := by omega
  have h0 := hu.1 0 hN
  have hs := clock_spacing hu (Nat.zero_le j) hj
  omega

/-- Every remaining target rank fits under the supplied height bound. -/
theorem target_room {N : ℕ} {r : Profile} (hr : ClockValid N r)
    {m i : ℕ} (hi : i < N) (top : ∀ j, j < N → r j ≤ m) :
    r i + (N - i) ≤ m + 1 := by
  have hlast : N - 1 < N := by omega
  have hile : i ≤ N - 1 := by omega
  have hs := clock_spacing hr hile hlast
  have hm := top (N - 1) hlast
  omega

/-- Once the input profile is already clear below k, no artificial initial
raising changes any internal node of the raw input tree. -/
theorem sweep_on_domain {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sweep k s u j = raised (k + s) u j := by
  have hlocal : ∀ {a b : Profile}, (∀ j, j < N → a j = b j) →
      ∀ q j, j < N → sweep k q a j = sweep k q b j := by
    intro a b hab q
    induction q with
    | zero => intro j hj; exact hab j hj
    | succ q ih =>
        intro j hj
        simp only [sweep, clearOne, ih j hj]
  intro j hj
  have heq : ∀ j, j < N → u j = raised k u j := by
    intro l hl
    exact (raised_eq_self lower l hl).symm
  calc
    sweep k s u j = sweep k s (raised k u) j := hlocal heq s j hj
    _ = raised (k + s) u j := congrFun (sweep_raised k s u) j

end CompressedDCT

/- Source module: Assembly.lean -/
namespace CompressedDCT

/-- Exact endpoint of repeated unit decrements on a specified raw-tree vertex. -/
theorem down_steps_closed (i d : ℕ) (u : Profile) :
    downSteps i d u = Function.update u i (u i - d) := by
  induction d with
  | zero =>
      funext j
      by_cases e : j = i
      · subst j; simp [downSteps]
      · simp [downSteps, Function.update, e]
  | succ d ih =>
      rw [downSteps, downOne, ih]
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self]
        omega
      · simp [Function.update, e]

/-- The source cost of an arbitrary valid gap start equals the closed formula. -/
theorem general_gap_cost {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    sweepCharge N k s u =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - u j) := by
  have hs := sweep_mass N k s u
  have heq : mass N (sweep k s u) = mass N (raised (k + s) u) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro j hj
    exact sweep_on_domain lower j (Finset.mem_range.mp hj)
  rw [heq] at hs
  have hd := raised_cost N (k + s) u
  omega

/-- One compilation step preserves the complete raw state and exact source cost. -/
theorem compile_event {α : Type*} (N : ℕ) (e : Event α) (st : State α)
    (ready : GoodEvent N e st) :
    sourceApply N e st = compiledApply N e st ∧
      sourceCost N e st = compiledCost N e st := by
  rcases st with ⟨u, t⟩
  cases e with
  | gap p k s =>
      constructor
      · apply Prod.ext
        · funext j
          by_cases hj : p ≤ j ∧ j < N
          · have hlocal := sweep_on_domain (N := N - p)
              (u := tailProfile p u) (s := s) ready.2 (j - p) (by omega)
            simpa only [sourceApply, compiledApply, offsetRaised, splice,
              if_pos hj] using hlocal
          · simp [sourceApply, compiledApply, offsetRaised, splice, hj]
        · rfl
      · exact general_gap_cost ready.2
  | lower i r =>
      constructor
      · simp only [sourceApply, compiledApply, down_steps_closed]
        congr 2
        have h : r ≤ u i := ready
        omega
      · rfl
  | topology f => exact ⟨rfl, rfl⟩

/-- Combined phase/event assembly: the compiled algorithm has exactly the
source final raw tree, every final timestamp, and the same accumulated length.
Only elementary source preconditions occur; output equality is not assumed. -/
theorem compiled_script_exact {α : Type*} {N : ℕ}
    {es : List (Event α)} {st : State α} (ready : SourceReady N es st) :
    runCompiled N es st = runSource N es st := by
  induction ready with
  | nil st => rfl
  | @cons e es st he hr ih =>
      have h := compile_event N e st he
      simp only [runCompiled, runSource]
      rw [← h.1, ih, ← h.2]

/-- The published source shortestness conclusion transfers to the compiled
complete script. The sole distance premise is exactly the cited source theorem. -/
theorem compiled_distance_transfer {α : Type*} {N d : ℕ}
    {es : List (Event α)} {st goal : State α}
    (ready : SourceReady N es st)
    (source_theorem : runSource N es st = (goal, d)) :
    runCompiled N es st = (goal, d) := by
  rw [compiled_script_exact ready, source_theorem]

end CompressedDCT

/- Source module: Validity.lean -/
/-! Legality of the raw topology operations in the full enclosing tree.
The rank-swap certificate says precisely that a vertex of rank i+1 has no
child of rank i: under Ranked, its two children must then have roots below i.
No theorem here assumes validity of the output tree. -/
namespace CompressedDCT

theorem ranks_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    ranks (mapRanks f t) = (ranks t).image f := by
  induction t with
  | leaf a => simp [mapRanks, ranks]
  | fork r x y ihx ihy =>
      simp [mapRanks, ranks, ihx, ihy, Finset.image_union]

theorem bags_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    rankBag (mapRanks f t) = (rankBag t).map f ∧
    leafBag (mapRanks f t) = leafBag t := by
  induction t with
  | leaf a => simp [mapRanks, rankBag, leafBag]
  | fork r x y ihx ihy =>
      simp [mapRanks, rankBag, leafBag, ihx.1, ihx.2, ihy.1, ihy.2,
        Multiset.map_add]

theorem unique_mapRanks {α : Type*} (f : ℕ → ℕ)
    (hf : Function.Injective f) (t : Shape α) (h : Unique t) :
    Unique (mapRanks f t) := by
  rcases bags_mapRanks f t with ⟨hr, hl⟩
  change (rankBag (mapRanks f t)).Nodup ∧ (leafBag (mapRanks f t)).Nodup
  rw [hr, hl]
  exact ⟨h.1.map hf, h.2⟩

theorem ranked_subtree {α : Type*} {N : ℕ} {s t : Shape α}
    (h : Subtree s t) (ht : Ranked N t) : Ranked N s := by
  revert ht
  induction h with
  | here => intro ht; exact ht
  | left h ih => intro ht; exact ih ht.2.1
  | right h ih => intro ht; exact ih ht.2.2.1

theorem ranks_below_root {α : Type*} {N i : ℕ} (t : Shape α)
    (ht : Ranked N t) (small : RootBelow i t) :
    ∀ q ∈ ranks t, q < i := by
  cases t with
  | leaf a => simp [ranks]
  | fork r x y =>
      intro q hq
      simp only [ranks, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact small
      · exact lt_trans (ht.2.2.2 q hq) small

theorem ranked_mapRanks {α : Type*} {N : ℕ} (f : ℕ → ℕ)
    (bound : ∀ q, q < N → f q < N) (t : Shape α)
    (ht : Ranked N t)
    (order : ∀ r x y, Subtree (.fork r x y) t →
      ∀ q ∈ ranks x ∪ ranks y, f q < f r) :
    Ranked N (mapRanks f t) := by
  revert ht order
  induction t with
  | leaf a => intro ht order; trivial
  | fork r x y ihx ihy =>
      intro ht order
      rcases ht with ⟨hr, hx, hy, hlow⟩
      refine ⟨bound r hr, ihx hx ?_, ihy hy ?_, ?_⟩
      · intro s a b hs q hq
        exact order s a b (Subtree.left hs) q hq
      · intro s a b hs q hq
        exact order s a b (Subtree.right hs) q hq
      · intro q hq
        rw [ranks_mapRanks, ranks_mapRanks, ← Finset.image_union] at hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact order r x y Subtree.here p hp

theorem swap_bound {N i q : ℕ} (hi : i + 1 < N) (hq : q < N) :
    Equiv.swap i (i + 1) q < N := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_strict {i q r : ℕ} (hqr : q < r)
    (excluded : ¬(q = i ∧ r = i + 1)) :
    Equiv.swap i (i + 1) q < Equiv.swap i (i + 1) r := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The predecessor need only be checked against the two immediate children.
This condition is forced when the two consecutive ranks are unrelated. -/
theorem rank_swap_ranked {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    Ranked N (mapRanks (Equiv.swap i (i + 1)) t) := by
  apply ranked_mapRanks _ (fun q hq => swap_bound hi hq) t ht
  intro r x y hs q hq
  have hr := ranked_subtree hs ht
  apply swap_strict (hr.2.2.2 q hq)
  rintro ⟨eq_q, eq_r⟩
  subst q
  subst r
  rcases noedge x y hs with ⟨hx, hy⟩
  rcases Finset.mem_union.mp hq with hqx | hqy
  · have hbad := ranks_below_root x hr.2.1 hx i hqx
    omega
  · have hbad := ranks_below_root y hr.2.2.1 hy i hqy
    omega

/-- An immediate-parent test supplies the certificate used by rank swapping.
There is no separate ancestry oracle or unproved order-preservation premise. -/
theorem no_child_rank_certificate {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t)
    (nochild : ∀ x y z,
      ¬Subtree (.fork (i + 1) (.fork i x y) z) t ∧
      ¬Subtree (.fork (i + 1) z (.fork i x y)) t) :
    ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y := by
  intro x y hs
  have hr := ranked_subtree hs ht
  constructor
  · cases x with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_left _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b y).1 hs
        change r < i
        omega
  · cases y with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_right _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b x).2 hs
        change r < i
        omega

/-- An unrelated adjacent rank swap preserves the complete raw-tree validity
predicate, including all ranks, all taxa, and the current clock. -/
theorem rank_swap_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t) := by
  refine ⟨rank_swap_ranked h.1 hi noedge,
    unique_mapRanks _ (Equiv.swap i (i + 1)).injective t h.2.1, ?_, h.2.2.2⟩
  rw [ranks_mapRanks, h.2.2.1]
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hr))
  · intro hq
    refine Finset.mem_image.mpr ⟨Equiv.swap i (i + 1) q, ?_, ?_⟩
    · exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hq))
    · simp

theorem rank_swap_event {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y)
    (unit : u (i + 1) = u i + 1) :
    TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t) :=
  TopologyEvent.rank i t h (rank_swap_dct_valid h hi noedge) unit

theorem mem_rankBag {α : Type*} (q : ℕ) (t : Shape α) :
    q ∈ rankBag t ↔ q ∈ ranks t := by
  induction t with
  | leaf a => simp [rankBag, ranks]
  | fork r x y ihx ihy => simp [rankBag, ranks, ihx, ihy, or_assoc]

theorem unique_children {α : Type*} {r : ℕ} {x y : Shape α}
    (h : Unique (.fork r x y)) : Unique x ∧ Unique y := by
  have hr := h.1
  have hl := h.2
  simp only [rankBag] at hr
  simp only [leafBag] at hl
  have hrxy := Multiset.nodup_add.mp hr
  have hrx := (Multiset.nodup_add.mp hrxy.1).2.1
  have hry := hrxy.2.1
  have hlxy := Multiset.nodup_add.mp hl
  exact ⟨⟨hrx, hlxy.1⟩, ⟨hry, hlxy.2.1⟩⟩

/-- The rank uniqueness already required by DCT excludes the crossed rank
from the opposite subtree; it is not an extra NNI assumption. -/
theorem nni_rank_absent {α : Type*} {i : ℕ} {x y z : Shape α}
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    i ∉ ranks z := by
  have hr := h.1
  change (({i + 1} + rankBag (.fork i x y)) + rankBag z).Nodup at hr
  have hd := (Multiset.nodup_add.mp hr).2.2
  intro hz
  have hi : i ∈ ({i + 1} : Multiset ℕ) + rankBag (.fork i x y) := by
    simp [rankBag]
  exact Multiset.disjoint_left.mp hd hi ((mem_rankBag i z).mpr hz)

theorem nni_ranks {α : Type*} (i : ℕ) (x y z : Shape α) :
    ranks (.fork (i + 1) (.fork i x y) z) =
      ranks (.fork (i + 1) (.fork i x z) y) := by
  ext q
  simp only [ranks, Finset.mem_insert, Finset.mem_union]
  tauto

theorem ranks_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (h : ranks s = ranks t) : ranks (plug c s) = ranks (plug c t) := by
  induction c with
  | hole => exact h
  | left r c y ih => simp only [plug, ranks, ih]
  | right r x c ih => simp only [plug, ranks, ih]

theorem bags_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (hr : rankBag s = rankBag t) (hl : leafBag s = leafBag t) :
    rankBag (plug c s) = rankBag (plug c t) ∧
    leafBag (plug c s) = leafBag (plug c t) := by
  induction c with
  | hole => exact ⟨hr, hl⟩
  | left r c y ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]
  | right r x c ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]

theorem ranked_plug_inner {α : Type*} {N : ℕ} (c : Context α)
    (s : Shape α) (h : Ranked N (plug c s)) : Ranked N s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih h.2.1
  | right r x c ih => intro h; exact ih h.2.2.1

theorem unique_plug_inner {α : Type*} (c : Context α) (s : Shape α)
    (h : Unique (plug c s)) : Unique s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih (unique_children h).1
  | right r x c ih => intro h; exact ih (unique_children h).2

/-- A ranked replacement with the same rank set remains ranked in any context. -/
theorem ranked_plug_replace {α : Type*} {N : ℕ} (c : Context α)
    {s t : Shape α} (ht : Ranked N t) (hr : ranks s = ranks t)
    (h : Ranked N (plug c s)) : Ranked N (plug c t) := by
  revert h
  induction c with
  | hole => intro h; exact ht
  | left r c y ih =>
      intro h
      refine ⟨h.1, ih h.2.1, h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq
  | right r x c ih =>
      intro h
      refine ⟨h.1, h.2.1, ih h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq

/-- The target-directed NNI preserves complete raw DCT validity at any depth. -/
theorem nni_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (c : Context α) (x y z : Shape α)
    (h : DCTValid N u (plug c (.fork (i + 1) (.fork i x y) z))) :
    DCTValid N u (plug c (.fork (i + 1) (.fork i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hr := nni_ranks i x y z
  have hnew := nni_ranked hlocal (nni_rank_absent hunique)
  rcases nni_bags i x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem ranks_subset_plug {α : Type*} (c : Context α) (s : Shape α) :
    ranks s ⊆ ranks (plug c s) := by
  induction c with
  | hole => exact fun q hq => hq
  | left r c y ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih hq))
  | right r x c ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih hq))

/-- A fixed lower-ranked subtree is preserved even when the NNI occurs deep
inside a raw tree; subtrees outside the changed branch are retained as well. -/
theorem nni_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (c : Context α) {s x y z : Shape α} (small : RootBelow i s)
    (ht : Ranked N (plug c (.fork (i + 1) (.fork i x y) z)))
    (h : Subtree s (plug c (.fork (i + 1) (.fork i x y) z))) :
    Subtree s (plug c (.fork (i + 1) (.fork i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_preserves_lower_subtree small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

theorem lca_rank_mem {α : Type*} [DecidableEq α] (a b : α)
    (t : Shape α) {r : ℕ} (h : lca a b t = some r) : r ∈ ranks t := by
  revert h
  induction t with
  | leaf z => intro h; simp [lca] at h
  | fork q x y ihx ihy =>
      intro h
      simp only [lca] at h
      split_ifs at h with hx hy
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihx h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihy h))
      · have heq : q = r := Option.some.inj h
        subst r
        simp [ranks]

theorem ranked_rank_bound {α : Type*} {N : ℕ} (t : Shape α)
    (ht : Ranked N t) {r : ℕ} (h : r ∈ ranks t) : r < N := by
  cases t with
  | leaf a => simp [ranks] at h
  | fork q x y =>
      simp only [ranks, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact ht.1
      · exact lt_trans (ht.2.2.2 r h) ht.1

theorem ranked_fork_swap {α : Type*} (N r : ℕ) (x y : Shape α) :
    Ranked N (.fork r x y) ↔ Ranked N (.fork r y x) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)

theorem ranked_forkWith_iff {α : Type*} (forward : Bool) (N r : ℕ)
    (x y : Shape α) :
    Ranked N (forkWith forward r x y) ↔ Ranked N (.fork r x y) := by
  cases forward with
  | false => exact ranked_fork_swap N r y x
  | true => rfl

theorem nni_oriented_ranked {α : Type*} {N i : ℕ} (outer inner : Bool)
    {x y z : Shape α}
    (h : Ranked N (forkWith outer (i + 1) (forkWith inner i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  have hn : Ranked N (.fork (i + 1) (.fork i x y) z) := by
    simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using h
  have hnew := nni_ranked hn notin
  simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using hnew

theorem nni_oriented_bags {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    rankBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      rankBag (forkWith outer (i + 1) (forkWith inner i x z) y) ∧
    leafBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      leafBag (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  constructor <;>
    simp [rankBag_forkWith, leafBag_forkWith, add_assoc, add_comm, add_left_comm]

theorem nni_oriented_ranks {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    ranks (forkWith outer (i + 1) (forkWith inner i x y) z) =
      ranks (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  ext q
  simp only [ranks_forkWith, Finset.mem_insert, Finset.mem_union]
  tauto

/-- Complete validity for every raw child-order pattern of a contextual NNI. -/
theorem nni_oriented_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (outer inner : Bool) (c : Context α) (x y z : Shape α)
    (h : DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hnormal : Unique (.fork (i + 1) (.fork i x y) z) := by
    simpa only [Unique, rankBag_forkWith, leafBag_forkWith, rankBag, leafBag] using hunique
  have hr := nni_oriented_ranks i outer inner x y z
  have hnew := nni_oriented_ranked outer inner hlocal (nni_rank_absent hnormal)
  rcases nni_oriented_bags i outer inner x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem lower_subtree_fork_iff {α : Type*} {i r : ℕ}
    {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (.fork r x y) ↔ Subtree s x ∨ Subtree s y := by
  constructor
  · intro h
    cases h with
    | here => change r < i at small; omega
    | left hs => exact Or.inl hs
    | right hs => exact Or.inr hs
  · rintro (h | h)
    · exact Subtree.left h
    · exact Subtree.right h

theorem lower_subtree_forkWith_iff {α : Type*} {i r : ℕ}
    (forward : Bool) {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (forkWith forward r x y) ↔ Subtree s x ∨ Subtree s y := by
  cases forward with
  | false =>
      change Subtree s (.fork r y x) ↔ Subtree s x ∨ Subtree s y
      rw [lower_subtree_fork_iff small hr]
      exact or_comm
  | true => exact lower_subtree_fork_iff small hr

theorem nni_oriented_preserves_lower_subtree {α : Type*} {i : ℕ}
    (outer inner : Bool) {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (forkWith outer (i + 1) (forkWith inner i x y) z)) :
    Subtree s (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)] at h
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)]
  tauto

theorem nni_oriented_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (outer inner : Bool) (c : Context α) {s x y z : Shape α}
    (small : RootBelow i s)
    (ht : Ranked N (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)))
    (h : Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_oriented_preserves_lower_subtree outer inner small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

/-- Every certified raw crossing preserves actual DCT validity. In particular,
no valid-output premise is built into Crossing or used by this proof. The
source's preceding gap jump supplies the consecutive-time condition. -/
theorem crossing_preserves_dct_valid {α : Type*} [DecidableEq α]
    {N : ℕ} {u : Profile} {a b : α} {s t : Shape α} {j k : ℕ}
    (cross : Crossing a b s j t k) (valid : DCTValid N u s) :
    DCTValid N u t := by
  cases cross with
  | rank k t hat noedge =>
      have hi : k + 1 < N := ranked_rank_bound s valid.1 (lca_rank_mem a b s hat)
      exact rank_swap_dct_valid valid hi noedge
  | nni k c x y z ha hb hxz hyz hao hbo =>
      exact nni_context_dct_valid c x y z valid
  | oriented k outer inner c x y z pair hxz hyz hao hbo =>
      exact nni_oriented_context_dct_valid outer inner c x y z valid

end CompressedDCT

/- Source module: Suffix.lean -/
namespace CompressedDCT

/-- Restricting to the unprocessed suffix gives exactly a valid local clock. -/
theorem tail_clock_valid {N p : ℕ} {u : Profile} (hu : ClockValid N u) :
    ClockValid (N - p) (tailProfile p u) := by
  constructor
  · intro j hj
    exact hu.1 (p + j) (by omega)
  · intro i j hij hj
    exact hu.2 (p + i) (p + j) (by omega) (by omega)

/-- The source's next-time lower bound yields the full suffix gap precondition. -/
theorem suffix_baseline {N p k : ℕ} {u : Profile} (hu : ClockValid N u)
    (start : k ≤ u p) :
    ∀ j, j < N - p → k + j ≤ u (p + j) := by
  intro j hj
  have h := clock_spacing hu (i := p) (j := p + j) (by omega) (by omega)
  have e : p + j - p = j := by omega
  rw [e] at h
  omega

/-- The concrete later-phase stable push never lowers any clock coordinate. -/
theorem offset_raised_ge (N p r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ offsetRaised N p r u j := by
  by_cases h : p ≤ j ∧ j < N
  · have e : p + (j - p) = j := Nat.add_sub_of_le h.1
    simp only [offsetRaised, splice, if_pos h, raised, tailProfile, e]
    exact le_max_left _ _
  · simp [offsetRaised, splice, h]

/-- In particular, every previously fixed rank keeps exactly its timestamp. -/
theorem offset_raised_prefix {N p r j : ℕ} (u : Profile) (hj : j < p) :
    offsetRaised N p r u j = u j := by
  simp [offsetRaised, splice, show ¬p ≤ j by omega]

/-- The global clock is valid after a stable push on any unprocessed suffix.
No cleared-prefix lower-bound premise is required. -/
theorem offset_raised_clock_valid {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (p r : ℕ) :
    ClockValid N (offsetRaised N p r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (offset_raised_ge N p r u j)
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hpi : p ≤ i
    · have hpj : p ≤ j := by omega
      have ei : p + (i - p) = i := Nat.add_sub_of_le hpi
      have ej : p + (j - p) = j := Nat.add_sub_of_le hpj
      simpa only [offsetRaised, splice, if_pos (show p ≤ i ∧ i < N from ⟨hpi, hi⟩),
        if_pos (show p ≤ j ∧ j < N from ⟨hpj, hj⟩), raised, tailProfile, ei, ej] using
        (max_lt_max (hu.2 i j hij hj) (show r + (i - p) < r + (j - p) by omega))
    · have hprefix : offsetRaised N p r u i = u i :=
        offset_raised_prefix u (by omega)
      rw [hprefix]
      exact lt_of_lt_of_le (hu.2 i j hij hj) (offset_raised_ge N p r u j)

/-- Reindexing the changed suffix accounts for exactly its clock increments. -/
theorem splice_cost {N p : ℕ} (hp : p ≤ N) (u v : Profile) :
    (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      ∑ j ∈ Finset.range (N - p), (v j - u (p + j)) := by
  have hsplit : (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      (∑ j ∈ Finset.range p, (splice N p u v j - u j)) +
      ∑ j ∈ Finset.range (N - p), (splice N p u v (p + j) - u (p + j)) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hp]
  rw [hsplit]
  have zero : (∑ j ∈ Finset.range p, (splice N p u v j - u j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h : ¬p ≤ j := by have := Finset.mem_range.mp hj; omega
    simp [splice, h]
  rw [zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : p + j < N := by have := Finset.mem_range.mp hj; omega
  simp [splice, hlt]

/-- A stable suffix push has a legal unit expansion of its exact increment cost. -/
theorem offset_raised_path {N p r : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N) :
    ClockPath N u (offsetRaised N p r u)
      (∑ j ∈ Finset.range (N - p),
        (raised r (tailProfile p u) j - tailProfile p u j)) := by
  have path := suffix_path hu (offset_raised_clock_valid hu p r)
    (fun j _ => offset_raised_ge N p r u j)
  have endpoint : suffix N 0 u (offsetRaised N p r u) = offsetRaised N p r u := by
    funext j
    by_cases hj : j < N
    · simp [suffix, hj]
    · simp [suffix, offsetRaised, splice, hj]
  rw [endpoint] at path
  have cost := splice_cost hp u (raised r (tailProfile p u))
  simpa only [offsetRaised, cost, tailProfile] using path

/-- The whole absent-time interval at an arbitrary target phase has the same
full raw clock state and source cost, and an honest legal unit expansion. -/
theorem suffix_gap_compression {N p k s : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N)
    (lower : ∀ j, j < N - p → k + j ≤ u (p + j)) :
    splice N p u (sweep k s (tailProfile p u)) = offsetRaised N p (k + s) u ∧
    sweepCharge (N - p) k s (tailProfile p u) =
      (∑ j ∈ Finset.range (N - p),
        (raised (k + s) (tailProfile p u) j - tailProfile p u j)) ∧
    ClockPath N u (offsetRaised N p (k + s) u)
      (sweepCharge (N - p) k s (tailProfile p u)) := by
  have cost := general_gap_cost (N := N - p) (u := tailProfile p u) (s := s) lower
  refine ⟨?_, cost, ?_⟩
  · funext j
    by_cases hj : p ≤ j ∧ j < N
    · simpa only [offsetRaised, splice, if_pos hj] using
        sweep_on_domain (N := N - p) (u := tailProfile p u) (s := s) lower
          (j - p) (by omega)
    · simp [offsetRaised, splice, hj]
  · rw [cost]
    exact offset_raised_path hu hp

/-- Height control for the concrete suffix update uses exactly the target's
remaining number of internal vertices. -/
theorem offset_raised_height {N p r m : ℕ} {u : Profile}
    (bound : ∀ j, j < N → u j ≤ m) (room : r + (N - p) ≤ m + 1) :
    ∀ j, j < N → offsetRaised N p r u j ≤ m := by
  intro j hj
  by_cases hpj : p ≤ j
  · have e : p + (j - p) = j := Nat.add_sub_of_le hpj
    simp only [offsetRaised, splice, if_pos (show p ≤ j ∧ j < N from ⟨hpj, hj⟩), raised, tailProfile, e]
    exact max_le (bound j hj) (by omega)
  · simpa [offsetRaised, splice, hpj] using bound j hj

/-- Every endpoint of a clock expansion remains a valid raw discrete tree. -/
theorem clock_path_dct_valid {α : Type*} {N k : ℕ} {u v : Profile}
    {t : Shape α} (path : ClockPath N u v k) (valid : DCTValid N u t) :
    DCTValid N v t := by
  cases path with
  | refl => exact valid
  | snoc path step => exact ⟨valid.1, valid.2.1, valid.2.2.1, step.2.1⟩

/-- Lowering one rank to any positive time above every earlier rank is valid.
The upper side follows from the original clock and the fact that this is a decrease. -/
theorem lower_clock_valid {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockValid N (Function.update u i r) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simpa using positive
    · simpa [Function.update, e] using hu.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hu.2 i k hjk hk
      simpa [Function.update, ek] using lt_of_le_of_lt decrease h
    · by_cases ek : k = i
      · subst k
        simpa [Function.update, ej] using above j hjk
      · simpa [Function.update, ej, ek] using hu.2 j k hjk hk

/-- A concrete downward jump, including the final target-time jump, expands
legally without enumerating the empty integer times in its construction. -/
theorem lower_clock_path {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i < N) (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockPath N u (Function.update u i r) (u i - r) := by
  have endpoint := lower_clock_valid hu positive decrease above
  have restore : Function.update u i (r + (u i - r)) = u := by
    rw [Nat.add_sub_of_le decrease]
    funext j
    by_cases e : j = i
    · subst j; simp
    · simp [Function.update, e]
  have start : ClockValid N (Function.update u i (r + (u i - r))) := by
    rw [restore]
    exact hu
  simpa only [restore] using length_block_down hi endpoint start

/-- Jumping immediately above the occupied predecessor supplies precisely
the consecutive-time condition required by the next rank/NNI event. -/
theorem predecessor_pull {N i : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i + 1 < N) :
    ClockPath N u (Function.update u (i + 1) (u i + 1))
      (u (i + 1) - (u i + 1)) ∧
    (Function.update u (i + 1) (u i + 1)) (i + 1) =
      (Function.update u (i + 1) (u i + 1)) i + 1 := by
  constructor
  · apply lower_clock_path hu hi (by omega)
    · have h := hu.2 i (i + 1) (by omega) hi
      omega
    · intro j hj
      by_cases e : j = i
      · subst j; omega
      · have hlt : j < i := by omega
        have h := hu.2 j i hlt (by omega)
        omega
  · simp [Function.update, show i ≠ i + 1 by omega]

end CompressedDCT
