import Mathlib

/-! Canonical definitions for the finite chamber-walk model and clock program.
The chamber relation is instantiated by consecutive-rank NNI/rank adjacency.
All coordinates use zero-based occupied ranks. -/
namespace TimeTreeLimit

noncomputable section

abbrev Clock (N : ℕ) := Fin N → ℝ
abbrev IClock (N : ℕ) := Fin N → ℤ
abbrev Slot (N : ℕ) := {i : ℕ // i + 1 < N}

def Slot.lo {N : ℕ} (i : Slot N) : Fin N := ⟨i.1, by have := i.2; omega⟩
def Slot.hi {N : ℕ} (i : Slot N) : Fin N := ⟨i.1 + 1, i.2⟩

def Cone {N : ℕ} (u : Clock N) : Prop :=
  (∀ i, 0 ≤ u i) ∧ Monotone u

def IValid {N : ℕ} (u : IClock N) : Prop :=
  (∀ i, (i.val : ℤ) + 1 ≤ u i) ∧
  (∀ i j, i ≤ j → u i + (j.val : ℤ) - (i.val : ℤ) ≤ u j)

def l1 {N : ℕ} (u v : Clock N) : ℝ := ∑ i, |u i - v i|
def l2 {N : ℕ} (u v : Clock N) : ℝ := Real.sqrt (∑ i, (u i - v i)^2)
def il1 {N : ℕ} (u v : IClock N) : ℝ :=
  ∑ i, |(u i : ℝ) - (v i : ℝ)|

def stair {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => u i + (i.val : ℝ) * δ
def embed {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * (u i : ℝ)
def slack {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * ((u i : ℝ) - (i.val : ℝ))
def quantize {N : ℕ} (δ : ℝ) (u : Clock N) : IClock N :=
  fun i => Int.floor (u i / δ) + (i.val : ℤ) + 1
def roundedSlack {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  slack δ (quantize δ u)

/-- Finite walks in the actual glued chamber model. A segment lies in one
ordered-time cone; a facet step changes the ranked chamber at an equal-time face. -/
inductive Walk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × Clock N) → (C × Clock N) → Type _
  | nil (c : C) (u : Clock N) (hu : Cone u) : Walk Adj (c,u) (c,u)
  | segment (c : C) (u v : Clock N) (hu : Cone u) (hv : Cone v)
      {z : C × Clock N} (tail : Walk Adj (c,v) z) : Walk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : Clock N) (hu : Cone u)
      (tie : u i.lo = u i.hi) (edge : Adj i c d)
      {z : C × Clock N} (tail : Walk Adj (d,u) z) : Walk Adj (c,u) z

def walkCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y} : Walk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => norm u v + walkCost norm tail
  | .facet _ _ _ _ _ _ _ tail => walkCost norm tail

def walkSegments {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℕ := by
  induction w with
  | nil => exact 0
  | segment _ _ _ _ _ _ n => exact n + 1
  | facet _ _ _ _ _ _ _ _ n => exact n

def walkFacets {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℕ := by
  induction w with
  | nil => exact 0
  | segment _ _ _ _ _ _ n => exact n
  | facet _ _ _ _ _ _ _ _ n => exact n + 1

def distance {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (norm : Clock N → Clock N → ℝ) (x y : C × Clock N) : ℝ :=
  sInf {r | ∃ w : Walk Adj x y, walkCost norm w = r}

/-- Integer-grid walks with exact Manhattan segments. Each such segment
expands to ordinary unit length moves, so this is a compact DCT path model. -/
inductive GridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : GridWalk Adj (c,u) (c,u)
  | segment (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      {z : C × IClock N} (tail : GridWalk Adj (c,v) z) : GridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : GridWalk Adj (d,u) z) : GridWalk Adj (c,u) z

def gridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => il1 u v + gridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + gridCost tail

/-- Topology is determined by the ranked FindPath schedule, independently of
clock values. A crossing lowers the active MRCA by one occupied rank. -/
inductive Event (N : ℕ)
  | raise (i : Fin N)
  | cross (i : Slot N)
  | settle (i : Fin N)

def stepClock {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : Clock N :=
  match e with
  | .raise i => fun j => if i ≤ j then max (u j) (v i + ((j.val : ℝ) - i.val)*δ) else u j
  | .cross i => Function.update u i.hi (u i.lo + δ)
  | .settle i => Function.update u i (v i)

def stepCost {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : ℝ :=
  match e with
  | .raise _ => ∑ j, (stepClock δ e u v j - u j)
  | .cross i => u i.hi - u i.lo
  | .settle i => u i - v i

def crossings {N : ℕ} : List (Event N) → ℕ
  | [] => 0
  | .cross _ :: es => crossings es + 1
  | _ :: es => crossings es

def eventCross {N : ℕ} : Event N → ℝ
  | .cross _ => 1
  | _ => 0

def execute {N : ℕ} (δ : ℝ) : List (Event N) → Clock N → Clock N → Clock N × ℝ
  | [], u, _ => (u,0)
  | e::es, u, v =>
      let tail := execute δ es (stepClock δ e u v) v
      (tail.1, stepCost δ e u v + tail.2)

def value {N : ℕ} (es : List (Event N)) (u v : Clock N) : ℝ :=
  (execute 0 es u v).2

/-- The standard coalescent-chain encoding of an actual ranked tree. Each
partition is the set of extant lineages after a specified number of merges. -/
abbrev Taxa (N : ℕ) := Fin (N+1)
abbrev Lineages (N : ℕ) := Finset (Finset (Taxa N))

def LineagePartition {N : ℕ} (p : Lineages N) : Prop :=
  (∀ A ∈ p, A.Nonempty) ∧
  (∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B) ∧
  p.biUnion id = Finset.univ

def Merge {N : ℕ} (p q : Lineages N) : Prop :=
  ∃ A ∈ p, ∃ B ∈ p, A ≠ B ∧ q = insert (A ∪ B) ((p.erase A).erase B)

structure RankedChamber (N : ℕ) where
  chain : Fin (N+1) → Lineages N
  partitions : ∀ i, LineagePartition (chain i)
  first : chain ⟨0,by omega⟩ = Finset.univ.image (fun a : Taxa N => {a})
  last : chain ⟨N,by omega⟩ = {Finset.univ}
  merges : ∀ i : Fin N,
    Merge (chain ⟨i.val,by omega⟩) (chain ⟨i.val+1,by omega⟩)

/-- Consecutive-rank NNI/rank adjacency: the two maximal coalescent chains
differ in precisely one intermediate partition. This is the published chain
description of RNNI, and identifies the actual shared equal-time facet. -/
def ChamberAdj {N : ℕ} (i : Slot N) (c d : RankedChamber N) : Prop :=
  c.chain ≠ d.chain ∧ ∀ k : Fin (N+1), k.val ≠ i.1+1 → c.chain k = d.chain k

end

end TimeTreeLimit
