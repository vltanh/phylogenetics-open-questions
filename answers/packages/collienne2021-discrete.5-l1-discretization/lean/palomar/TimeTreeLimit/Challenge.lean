import Mathlib

/-! Independent challenge. All definitions and theorem signatures are
copied from canonical sources; only theorem proofs are placeholders. -/

/- Source module: Defs.lean -/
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
    {x y} : Walk Adj x y → ℕ
  | .nil _ _ _ => 0
  | .segment _ _ _ _ _ tail => walkSegments tail + 1
  | .facet _ _ _ _ _ _ _ tail => walkSegments tail

def walkFacets {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : Walk Adj x y → ℕ
  | .nil _ _ _ => 0
  | .segment _ _ _ _ _ tail => walkFacets tail
  | .facet _ _ _ _ _ _ _ tail => walkFacets tail + 1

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

/- Source module: Norms.lean -/
namespace TimeTreeLimit
noncomputable section

theorem l1_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l1 u v := by
  sorry

theorem l1_self {N : ℕ} (u : Clock N) : l1 u u = 0 := by
  sorry

theorem l1_symm {N : ℕ} (u v : Clock N) : l1 u v = l1 v u := by
  sorry

theorem l1_triangle {N : ℕ} (u v w : Clock N) :
    l1 u w ≤ l1 u v + l1 v w := by
  sorry

theorem l1_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u v : Clock N) :
    l1 (fun i => a*u i) (fun i => a*v i) = a*l1 u v := by
  sorry

theorem l1_translate {N : ℕ} (b : ℝ) (u v : Clock N) :
    l1 (fun i => u i+b) (fun i => v i+b) = l1 u v := by
  sorry

theorem l2_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l2 u v := by
  sorry

theorem l2_self {N : ℕ} (u : Clock N) : l2 u u = 0 := by
  sorry

theorem l2_symm {N : ℕ} (u v : Clock N) : l2 u v = l2 v u := by
  sorry

theorem l2_sq {N : ℕ} (u v : Clock N) :
    (l2 u v)^2 = ∑ i, (u i-v i)^2 := by
  sorry

theorem l2_le_l1 {N : ℕ} (u v : Clock N) : l2 u v ≤ l1 u v := by
  sorry

theorem l1_le_sqrt_mul_l2 {N : ℕ} (u v : Clock N) :
    l1 u v ≤ Real.sqrt N * l2 u v := by
  sorry

theorem l2_triangle {N : ℕ} (u v w : Clock N) :
    l2 u w ≤ l2 u v + l2 v w := by
  sorry

theorem walk_cost_comparison {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (w : Walk Adj x y) :
    walkCost l2 w ≤ walkCost l1 w ∧
      walkCost l1 w ≤ Real.sqrt N * walkCost l2 w := by
  sorry

theorem walk_cost_nonneg {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y}
    (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
    (w : Walk Adj x y) : 0 ≤ walkCost norm w := by
  sorry

theorem walk_projection_lower {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ)
    (self : ∀ u, norm u u = 0)
    (triangle : ∀ u v w, norm u w ≤ norm u v+norm v w)
    {x y} (w : Walk Adj x y) : norm x.2 y.2 ≤ walkCost norm w := by
  sorry

theorem translated_l1 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l1 u (fun i => u i+a) = (N:ℝ)*a := by
  sorry

theorem translated_l2 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l2 u (fun i => u i+a) = Real.sqrt N*a := by
  sorry

theorem distance_in_one_chamber {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u v : Clock N}
    (hu : Cone u) (hv : Cone v)
    (norm : Clock N → Clock N → ℝ)
    (nonneg : ∀ x y, 0 ≤ norm x y) (self : ∀ x, norm x x = 0)
    (triangle : ∀ x y z, norm x z ≤ norm x y+norm y z) :
    distance Adj norm (c,u) (c,v) = norm u v := by
  sorry

theorem cone_translate {N : ℕ} {u : Clock N} (hu : Cone u)
    {a : ℝ} (ha : 0 ≤ a) : Cone (fun i => u i+a) := by
  sorry

theorem sharp_dimension_example {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u : Clock N} (hu : Cone u) :
    distance Adj l1 (c,u) (c,fun i => u i+1) = (N:ℝ) ∧
    distance Adj l2 (c,u) (c,fun i => u i+1) = Real.sqrt N := by
  sorry

theorem distance_norm_comparison {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × Clock N}
    (paths : Nonempty (Walk Adj x y)) :
    distance Adj l2 x y ≤ distance Adj l1 x y ∧
      distance Adj l1 x y ≤ Real.sqrt N * distance Adj l2 x y := by
  sorry

theorem root_raise_cone {N : ℕ} {u : Clock (N+1)} (hu : Cone u) :
    Cone (Function.update u (Fin.last N) (u (Fin.last N)+1)) := by
  sorry

theorem root_raise_l1 {N : ℕ} (u : Clock (N+1)) :
    l1 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem root_raise_l2 {N : ℕ} (u : Clock (N+1)) :
    l2 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem sharp_single_coordinate {N : ℕ} {C : Type*}
    {Adj : Slot (N+1) → C → C → Prop} (c : C) {u : Clock (N+1)} (hu : Cone u) :
    distance Adj l1 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 ∧
    distance Adj l2 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem no_scalar_conversion (N : ℕ) {C : Type*}
    {Adj : Slot (N+2) → C → C → Prop} (c : C) :
    ¬ ∃ a : ℝ, ∀ u v : Clock (N+2), Cone u → Cone v →
      a*distance Adj l1 (c,u) (c,v) = distance Adj l2 (c,u) (c,v) := by
  sorry

end

end TimeTreeLimit

/- Source module: Walks.lean -/
/-! The finite chamber-walk transfer.  Its hypotheses contain only ordinary
integer-grid shortestness and a real limit, not the desired continuous metric
identification.  Metric.lean proves that limit for the clock program. -/
namespace TimeTreeLimit

noncomputable section

theorem quantize_valid {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : IValid (quantize δ u) := by
  sorry

theorem slack_cone {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {u : IClock N} (hu : IValid u) : Cone (slack δ u) := by
  sorry

theorem quantize_facet {N : ℕ} {δ : ℝ} {u : Clock N} (i : Slot N)
    (htie : u i.lo = u i.hi) :
    quantize δ u i.hi = quantize δ u i.lo + 1 := by
  sorry

theorem slack_facet {N : ℕ} (δ : ℝ) {u : IClock N} (i : Slot N)
    (hunit : u i.hi = u i.lo + 1) : slack δ u i.lo = slack δ u i.hi := by
  sorry

theorem l1_slack {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u v : IClock N) :
    l1 (slack δ u) (slack δ v) = δ * il1 u v := by
  sorry

theorem roundedSlack_formula {N : ℕ} (δ : ℝ) (u : Clock N) (i : Fin N) :
    roundedSlack δ u i = δ * ((Int.floor (u i / δ) : ℝ) + 1) := by
  sorry

theorem roundedSlack_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |roundedSlack δ u i - u i| ≤ δ := by
  sorry

theorem roundedSlack_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (roundedSlack δ u) ≤ (N : ℝ) * δ := by
  sorry

theorem roundedSlack_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (roundedSlack δ u) := by
  sorry

theorem quantize_segment_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Clock N) :
    δ * il1 (quantize δ u) (quantize δ v) ≤ l1 u v + 2 * (N : ℝ) * δ := by
  sorry

def liftWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × Clock N} (δ : ℝ) (hδ : 0 < δ) :
    Walk Adj x y → GridWalk Adj (x.1, quantize δ x.2) (y.1, quantize δ y.2)
  | .nil c u hu => .nil c (quantize δ u) (quantize_valid hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (quantize δ u) (quantize δ v) (quantize_valid hδ hu)
        (quantize_valid hδ hv) (liftWalk δ hδ tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (quantize δ u) (quantize_valid hδ hu) (quantize_facet i tie)
        edge (liftWalk δ hδ tail)

def projectGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × IClock N} (δ : ℝ) (hδ : 0 ≤ δ) :
    GridWalk Adj x y → Walk Adj (x.1, slack δ x.2) (y.1, slack δ y.2)
  | .nil c u hu => .nil c (slack δ u) (slack_cone hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (slack δ u) (slack δ v) (slack_cone hδ hu)
        (slack_cone hδ hv) (projectGridWalk δ hδ tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i (slack δ u) (slack_cone hδ hu) (slack_facet δ i unit)
        edge (projectGridWalk δ hδ tail)

def walkError {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℝ :=
  2 * (N : ℝ) * (walkSegments w : ℝ) + (walkFacets w : ℝ)

theorem walkError_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkError w := by
  sorry

theorem liftWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 < δ)
    (w : Walk Adj x y) :
    δ * gridCost (liftWalk δ hδ w) ≤ walkCost l1 w + δ * walkError w := by
  sorry

theorem projectGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : GridWalk Adj x y) :
    walkCost l1 (projectGridWalk δ hδ w) ≤ δ * gridCost w := by
  sorry

def appendWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y z} : Walk Adj x y → Walk Adj y z → Walk Adj x z
  | .nil _ _ _, q => q
  | .segment c u v hu hv tail, q => .segment c u v hu hv (appendWalk tail q)
  | .facet c d i u hu tie edge tail, q => .facet c d i u hu tie edge (appendWalk tail q)

theorem appendWalk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y z} (p : Walk Adj x y) (q : Walk Adj y z) :
    walkCost norm (appendWalk p q) = walkCost norm p + walkCost norm q := by
  sorry

def closeGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v : Clock N} (hu : Cone u) (hv : Cone v) (δ : ℝ) (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    Walk Adj (c,u) (d,v) :=
  .segment c u (roundedSlack δ u) hu (roundedSlack_cone hδ hu)
    (appendWalk (projectGridWalk δ (le_of_lt hδ) q)
      (.segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)))

theorem closeGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    walkCost l1 (closeGridWalk hu hv δ hδ q) ≤ δ * gridCost q + 2 * (N : ℝ) * δ := by
  sorry

theorem walkCost_l1_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkCost l1 w := by
  sorry

theorem distance_l1_le_walk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : distance Adj l1 x y ≤ walkCost l1 w := by
  sorry

def adjustWalkEndpoints {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (w : Walk Adj (c,u') (d,v')) : Walk Adj (c,u) (d,v) :=
  .segment c u u' hu hu'
    (appendWalk w (.segment d v' v hv' hv (.nil d v hv)))

theorem distance_l1_endpoint_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u') (d,v'))) :
    distance Adj l1 (c,u) (d,v) ≤
      distance Adj l1 (c,u') (d,v') + l1 u u' + l1 v v' := by
  sorry

theorem distance_l1_endpoints_lipschitz {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u) (d,v)))
    (paths' : Nonempty (Walk Adj (c,u') (d,v'))) :
    |distance Adj l1 (c,u) (d,v) - distance Adj l1 (c,u') (d,v')| ≤
      l1 u u' + l1 v v' := by
  sorry

def GridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : GridWalk Adj x y, gridCost q = D) ∧
    ∀ q : GridWalk Adj x y, D ≤ gridCost q

theorem le_of_scaled_small_errors {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) : a ≤ b := by
  sorry

theorem distance_eq_grid_limit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) (D : ℝ → ℝ) (L : ℝ)
    (shortest : ∀ δ : ℝ, 0 < δ →
      GridMinimum Adj (c,quantize δ u) (d,quantize δ v) (D δ))
    (limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ * D δ - L| ≤ ε) :
    distance Adj l1 (c,u) (d,v) = L := by
  sorry

end

end TimeTreeLimit

/- Source module: Height.lean -/
/-! Clipping paths proves that an optional common root-height ceiling does
not change either intrinsic metric between endpoints below the ceiling. -/
namespace TimeTreeLimit

noncomputable section

def clipClock {N : ℕ} (H : ℝ) (u : Clock N) : Clock N := fun i => min (u i) H

def walkBounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) {x y} : Walk Adj x y → Prop
  | .nil _ u _ => ∀ i, u i ≤ H
  | .segment _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail
  | .facet _ _ _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail

theorem clip_clock_cone {N : ℕ} {H : ℝ} (hH : 0 ≤ H)
    {u : Clock N} (hu : Cone u) : Cone (clipClock H u) := by
  sorry

theorem clip_clock_fixed {N : ℕ} {H : ℝ} {u : Clock N}
    (hu : ∀ i, u i ≤ H) : clipClock H u = u := by
  sorry

theorem clip_abs_le (H a b : ℝ) : |min a H-min b H| ≤ |a-b| := by
  sorry

theorem clip_l1_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l1 (clipClock H u) (clipClock H v) ≤ l1 u v := by
  sorry

theorem clip_l2_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l2 (clipClock H u) (clipClock H v) ≤ l2 u v := by
  sorry

def clipWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} :
    Walk Adj x y → Walk Adj (x.1,clipClock H x.2) (y.1,clipClock H y.2)
  | .nil c u hu => .nil c (clipClock H u) (clip_clock_cone hH hu)
  | .segment c u v hu hv tail =>
      .segment c (clipClock H u) (clipClock H v)
        (clip_clock_cone hH hu) (clip_clock_cone hH hv) (clipWalk H hH tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (clipClock H u) (clip_clock_cone hH hu)
        (by simp only [clipClock,tie]) edge (clipWalk H hH tail)

theorem clip_walk_bounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} (w : Walk Adj x y) :
    walkBounded H (clipWalk H hH w) := by
  sorry

theorem clip_walk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y} (w : Walk Adj x y) :
    walkCost norm (clipWalk H hH w) ≤ walkCost norm w := by
  sorry

theorem bounded_competitor {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y : C × Clock N} (hx : ∀ i, x.2 i ≤ H) (hy : ∀ i, y.2 i ≤ H)
    (w : Walk Adj x y) :
    ∃ q : Walk Adj x y, walkBounded H q ∧ walkCost norm q ≤ walkCost norm w := by
  sorry

end

end TimeTreeLimit

/- Source module: IntegerPaths.lean -/
/-! Exact unit expansion of a same-chamber integer Manhattan segment.
This closes the connection between GridWalk's compact segments and the
ordinary single-event-time moves in DCT. -/
namespace TimeTreeLimit

noncomputable section

def clockSteps {N : ℕ} (u v : IClock N) : ℕ :=
  ∑ i, (u i - v i).natAbs

def UnitClockStep {N : ℕ} (u v : IClock N) : Prop :=
  ∃ i : Fin N,
    v = Function.update u i (u i - 1) ∨ v = Function.update u i (u i + 1)

inductive UnitClockPath {N : ℕ} : IClock N → IClock N → Type
  | nil (u : IClock N) (hu : IValid u) : UnitClockPath u u
  | step (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : IClock N} (tail : UnitClockPath v z) :
      UnitClockPath u z

def unitClockLength {N : ℕ} {u v : IClock N} : UnitClockPath u v → ℕ
  | .nil _ _ => 0
  | .step _ _ _ _ _ tail => unitClockLength tail + 1

theorem clockSteps_cast {N : ℕ} (u v : IClock N) :
    (clockSteps u v : ℝ) = il1 u v := by
  sorry

theorem lower_leftmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : v i < u i)
    (left : ∀ j, j < i → u j ≤ v j) :
    IValid (Function.update u i (u i - 1)) := by
  sorry

theorem raise_rightmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : u i < v i)
    (right : ∀ j, i < j → v j ≤ u j) :
    IValid (Function.update u i (u i + 1)) := by
  sorry

theorem lower_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : v i < u i) :
    clockSteps (Function.update u i (u i - 1)) v + 1 = clockSteps u v := by
  sorry

theorem raise_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : u i < v i) :
    clockSteps (Function.update u i (u i + 1)) v + 1 = clockSteps u v := by
  sorry

theorem decreasing_clock_step {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (hne : u ≠ v) :
    ∃ u' : IClock N, IValid u' ∧ UnitClockStep u u' ∧
      clockSteps u' v + 1 = clockSteps u v := by
  sorry

theorem integer_manhattan_expansion {N : ℕ} (u v : IClock N)
    (hu : IValid u) (hv : IValid v) :
    ∃ p : UnitClockPath u v, (unitClockLength p : ℝ) = il1 u v := by
  sorry

end

end TimeTreeLimit

/- Source module: Program.lean -/
namespace TimeTreeLimit
noncomputable section

/-- The elementary algebra behind the rank-slack change of variables. -/
theorem max_translate (a b c : ℝ) : max (a+c) (b+c) = max a b + c := by
  sorry

theorem stair_embed {N : ℕ} (δ : ℝ) (u : IClock N) :
    stair δ (slack δ u) = embed δ u := by
  sorry

theorem step_clock_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (stair δ u) (stair δ v) =
      stair δ (stepClock 0 e u v) := by
  sorry

theorem step_cost_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (stair δ u) (stair δ v) =
      stepCost 0 e u v + δ*eventCross e := by
  sorry

theorem execute_stair {N : ℕ} (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (stair δ u) (stair δ v) =
      (stair δ (execute 0 es u v).1,
        (execute 0 es u v).2 + δ*(crossings es : ℝ)) := by
  sorry

theorem grid_program_decomposition {N : ℕ} (δ : ℝ) (es : List (Event N))
    (u v : IClock N) :
    (execute δ es (embed δ u) (embed δ v)).2 =
      value es (slack δ u) (slack δ v) + δ*(crossings es : ℝ) := by
  sorry

theorem continuous_step_clock {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepClock δ e p.1 p.2) := by
  sorry

theorem continuous_step_cost {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepCost δ e p.1 p.2) := by
  sorry

theorem continuous_execute {N : ℕ} (δ : ℝ) (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => execute δ es p.1 p.2) := by
  sorry

theorem continuous_value {N : ℕ} (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => value es p.1 p.2) := by
  sorry

theorem max_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (a*x) (a*y) = a*max x y := by
  sorry

theorem step_clock_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      fun j => a*stepClock δ e u v j := by
  sorry

theorem step_cost_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      a*stepCost δ e u v := by
  sorry

theorem execute_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute (a*δ) es (fun j => a*u j) (fun j => a*v j) =
      ((fun j => a*(execute δ es u v).1 j), a*(execute δ es u v).2) := by
  sorry

theorem value_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : List (Event N)) (u v : Clock N) :
    value es (fun j => a*u j) (fun j => a*v j) = a*value es u v := by
  sorry

theorem step_clock_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (fun j => u j+b) (fun j => v j+b) =
      fun j => stepClock δ e u v j+b := by
  sorry

theorem step_cost_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (fun j => u j+b) (fun j => v j+b) = stepCost δ e u v := by
  sorry

theorem execute_translate {N : ℕ} (b δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (fun j => u j+b) (fun j => v j+b) =
      ((fun j => (execute δ es u v).1 j+b), (execute δ es u v).2) := by
  sorry

theorem value_translate {N : ℕ} (b : ℝ) (es : List (Event N)) (u v : Clock N) :
    value es (fun j => u j+b) (fun j => v j+b) = value es u v := by
  sorry

theorem max_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b-max c d| ≤ ε := by
  sorry

theorem difference_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a-b)-(c-d)| ≤ 2*ε := by
  sorry

theorem step_clock_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    ∀ i, |stepClock 0 e u v i-stepClock 0 e u' v' i| ≤ ε := by
  sorry

theorem step_cost_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    |stepCost 0 e u v-stepCost 0 e u' v'| ≤ 2*((N:ℝ)+1)*ε := by
  sorry

theorem execute_close {N : ℕ} (es : List (Event N))
    {u v u' v' : Clock N} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    (∀ i, |(execute 0 es u v).1 i-(execute 0 es u' v').1 i| ≤ ε) ∧
    |(execute 0 es u v).2-(execute 0 es u' v').2| ≤
      2*((N:ℝ)+1)*(es.length:ℝ)*ε := by
  sorry

end

end TimeTreeLimit

/- Source module: Metric.lean -/
namespace TimeTreeLimit
noncomputable section

def gridValue {N : ℕ} (es : List (Event N)) (δ : ℝ) (u v : Clock N) : ℝ :=
  (execute 1 es (embed 1 (quantize δ u)) (embed 1 (quantize δ v))).2

theorem scaled_grid_program {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : IClock N) :
    δ*(execute 1 es (embed 1 u) (embed 1 v)).2 =
      value es (slack δ u) (slack δ v)+δ*(crossings es:ℝ) := by
  sorry

theorem grid_value_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (es : List (Event N)) (u v : Clock N) :
    |δ*gridValue es δ u v-value es u v| ≤
      (2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ))*δ := by
  sorry

theorem grid_value_small_error {N : ℕ} (es : List (Event N)) (u v : Clock N) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ*gridValue es δ u v-value es u v| ≤ ε := by
  sorry

theorem distance_eq_value {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  sorry

theorem ranked_tree_l1_value {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum ChamberAdj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v := by
  sorry

theorem grid_distance_decomposition {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    (execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance Adj l1 (c,slack 1 p) (d,slack 1 q)+(crossings es:ℝ) := by
  sorry

def centeredClock {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => δ*((Int.floor (u i/δ):ℝ)+1/2)

theorem centered_clock_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (centeredClock δ u) := by
  sorry

theorem centered_clock_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |centeredClock δ u i-u i| ≤ δ/2 := by
  sorry

theorem centered_clock_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (centeredClock δ u) ≤ (N:ℝ)*δ/2 := by
  sorry

theorem rounded_centered {N : ℕ} (δ : ℝ) (u : Clock N) :
    roundedSlack δ u = fun i => centeredClock δ u i+δ/2 := by
  sorry

theorem corrected_grid_value {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : Clock N) :
    δ*gridValue es δ u v-δ*(crossings es:ℝ) =
      value es (centeredClock δ u) (centeredClock δ v) := by
  sorry

theorem walk_exists_from_source {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    Nonempty (Walk Adj (c,u) (d,v)) := by
  sorry

theorem corrected_grid_error {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-distance Adj l1 (c,u) (d,v)| ≤
      (N:ℝ)*δ := by
  sorry

theorem uncorrected_grid_interval {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    ((crossings es:ℝ)-N)*δ ≤ δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ∧
    δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ≤ ((crossings es:ℝ)+N)*δ := by
  sorry

theorem euclidean_value_certificate {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance Adj l2 (c,u) (d,v) ∧
      distance Adj l2 (c,u) (d,v) ≤ value es u v := by
  sorry

end

end TimeTreeLimit

/- Source module: UnitGrid.lean -/
/-! Ordinary DCT unit moves and the exact bridge to compact GridWalk paths. -/
namespace TimeTreeLimit

noncomputable section

inductive UnitGridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : UnitGridWalk Adj (c,u) (c,u)
  | time (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : C × IClock N}
      (tail : UnitGridWalk Adj (c,v) z) : UnitGridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : UnitGridWalk Adj (d,u) z) :
      UnitGridWalk Adj (c,u) z

def unitGridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .time _ _ _ _ _ _ tail => 1 + unitGridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + unitGridCost tail

def prependClockPath {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c : C} {u v : IClock N} {z : C × IClock N} :
    UnitClockPath u v → UnitGridWalk Adj (c,v) z → UnitGridWalk Adj (c,u) z
  | .nil _ _, q => q
  | .step a b ha hb move tail, q => .time c a b ha hb move (prependClockPath tail q)

theorem prependClockPath_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c : C} {u v : IClock N} {z : C × IClock N}
    (p : UnitClockPath u v) (q : UnitGridWalk Adj (c,v) z) :
    unitGridCost (prependClockPath p q) = (unitClockLength p : ℝ) + unitGridCost q := by
  sorry

def expandGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → UnitGridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      prependClockPath (Classical.choose (integer_manhattan_expansion u v hu hv))
        (expandGridWalk tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i u hu unit edge (expandGridWalk tail)

theorem expandGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : GridWalk Adj x y) :
    unitGridCost (expandGridWalk p) = gridCost p := by
  sorry

theorem unit_clock_step_l1 {N : ℕ} {u v : IClock N} (move : UnitClockStep u v) :
    il1 u v = 1 := by
  sorry

def compressUnitGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → GridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .time c u v hu hv _ tail => .segment c u v hu hv (compressUnitGridWalk tail)
  | .facet c d i u hu unit edge tail => .facet c d i u hu unit edge (compressUnitGridWalk tail)

theorem compressUnitGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : UnitGridWalk Adj x y) :
    gridCost (compressUnitGridWalk p) = unitGridCost p := by
  sorry

def UnitGridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : UnitGridWalk Adj x y, unitGridCost q = D) ∧
    ∀ q : UnitGridWalk Adj x y, D ≤ unitGridCost q

/-- Thus the only shortestness premise in the metric theorem can be the
published statement for literal unit DCT moves, with no extra macro premise. -/
theorem grid_minimum_iff_unit_minimum {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × IClock N} {D : ℝ} :
    GridMinimum Adj x y D ↔ UnitGridMinimum Adj x y D := by
  sorry

theorem distance_eq_value_from_unit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  sorry

end

end TimeTreeLimit

/- Source module: Quotient.lean -/
/-! Independence of ranked binary refinements at glued zero-time faces. -/
namespace TimeTreeLimit

noncomputable section

theorem chamber_adj_symm {N : ℕ} {i : Slot N} {c d : RankedChamber N}
    (h : ChamberAdj i c d) : ChamberAdj i d c := by
  sorry

def reverseWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} :
    Walk Adj x y → Walk Adj y x
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      appendWalk (reverseWalk symm tail) (.segment c v u hv hu (.nil c u hu))
  | .facet c d i u hu tie edge tail =>
      appendWalk (reverseWalk symm tail)
        (.facet d c i u hu tie (symm i c d edge) (.nil c u hu))

theorem reverseWalk_l1_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} (w : Walk Adj x y) :
    walkCost l1 (reverseWalk symm w) = walkCost l1 w := by
  sorry

theorem distance_l1_prepend_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (pfx : Walk Adj x z) (paths : Nonempty (Walk Adj z y)) :
    distance Adj l1 x y ≤ walkCost l1 pfx + distance Adj l1 z y := by
  sorry

theorem distance_l1_append_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (suffix : Walk Adj z y) (paths : Nonempty (Walk Adj x z)) :
    distance Adj l1 x y ≤ distance Adj l1 x z + walkCost l1 suffix := by
  sorry

theorem zero_refinement_invariance {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x x' y y'}
    (px : Walk Adj x x') (py : Walk Adj y y')
    (hx : walkCost l1 px = 0) (hy : walkCost l1 py = 0)
    (paths : Nonempty (Walk Adj x' y')) :
    distance Adj l1 x y = distance Adj l1 x' y' := by
  sorry

end

end TimeTreeLimit

/- Source module: Sharp.lean -/
/-! Explicit sharpness of the centered grid error. No source shortest-path
hypothesis is needed: both endpoints remain in a single ranked chamber. -/
namespace TimeTreeLimit

noncomputable section

def nearSource {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+1-ε
def nearTarget {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+2+ε

theorem floor_of_bounds {x : ℝ} {k : ℤ}
    (lower : (k:ℝ) ≤ x) (upper : x < (k:ℝ)+1) : Int.floor x = k := by
  sorry

theorem near_source_cone {N : ℕ} {ε : ℝ} (hε : ε < 1/2) :
    Cone (nearSource (N:=N) ε) := by
  sorry

theorem near_target_translate {N : ℕ} (ε : ℝ) :
    nearTarget (N:=N) ε = fun i => nearSource ε i+(1+2*ε) := by
  sorry

theorem near_source_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearSource ε i) = 2*(i.val:ℤ) := by
  sorry

theorem near_target_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearTarget ε i) = 2*(i.val:ℤ)+2 := by
  sorry

theorem near_centered_translate {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    centeredClock 1 (nearTarget (N:=N) ε) =
      fun i => centeredClock 1 (nearSource ε) i+2 := by
  sorry

theorem sharp_rounding_family {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
      (c,centeredClock 1 (nearTarget ε)) -
    distance Adj l1 (c,nearSource ε) (c,nearTarget ε) = (N:ℝ)*(1-2*ε) := by
  sorry

theorem sharp_rounding_coefficient {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {a : ℝ}
    (ha : 0 ≤ a) (haN : a < N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      a < distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
        (c,centeredClock 1 (nearTarget ε)) -
      distance Adj l1 (c,nearSource ε) (c,nearTarget ε) := by
  sorry

end

end TimeTreeLimit

/- Source module: Main.lean -/
/-! Headline statements with only the literal published unit-move minimum as
the external source premise. All new metric and approximation steps are proved. -/
namespace TimeTreeLimit

noncomputable section

theorem ranked_l1_from_unit {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v := by
  sorry

theorem exact_scaled_decomposition {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {δ : ℝ} (hδ : 0 ≤ δ) {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    δ*(execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance ChamberAdj l1 (c,slack δ p) (d,slack δ q)+δ*(crossings es:ℝ) := by
  sorry

theorem ranked_corrected_grid_error {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-
      distance ChamberAdj l1 (c,u) (d,v)| ≤ (N:ℝ)*δ := by
  sorry

theorem ranked_euclidean_certificate {N : ℕ} (hN : 0 < N)
    {c d : RankedChamber N} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance ChamberAdj l2 (c,u) (d,v) ∧
      distance ChamberAdj l2 (c,u) (d,v) ≤ value es u v := by
  sorry

end

end TimeTreeLimit
