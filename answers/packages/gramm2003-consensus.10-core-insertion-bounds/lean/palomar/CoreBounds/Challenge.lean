module
public import Mathlib

/-! # Independent core-insertion statement of record

The Challenge fixes the definitions and leaves the theorem bodies open.
-/
@[expose] public section

namespace CoreBounds
open scoped BigOperators

inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | fork : BTree α → BTree α → BTree α
  deriving DecidableEq

def mergeOpt {α : Type*} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, b => b
  | a, none => a
  | some a, some b => some (.fork a b)

def prune {α : Type*} (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork a b => mergeOpt (prune keep a) (prune keep b)

def allLeaves {α : Type*} (keep : α → Bool) : BTree α → Prop
  | .leaf a => keep a = true
  | .fork a b => allLeaves keep a ∧ allLeaves keep b

def graft {α : Type*} : List α → BTree α → BTree α
  | [], t => t
  | a :: xs, t => .fork (.leaf a) (graft xs t)

def decorate {α : Type*} (bucket : List Bool → List α) : BTree α → BTree α
  | .leaf a => graft (bucket []) (.leaf a)
  | .fork a b => graft (bucket [])
      (.fork (decorate (fun p => bucket (false :: p)) a)
             (decorate (fun p => bucket (true :: p)) b))

def nodePaths {α : Type*} : BTree α → List (List Bool)
  | .leaf _ => [[]]
  | .fork a b => [] :: ((nodePaths a).map (false :: ·) ++
                        (nodePaths b).map (true :: ·))

def leafCount {α : Type*} : BTree α → ℕ
  | .leaf _ => 1
  | .fork a b => leafCount a + leafCount b

/-- Minimum over an explicitly finite, nonempty state set. -/
noncomputable def minimum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) : ℚ :=
  (Finset.univ.image f).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- For core labels 0,1,2,3 and outside label 4, the four arm supports are
0124,0134,0234,1234. Codes are ab|cd, ac|bd, ad|bc in increasing label order.
Rows enumerate the five insertions into each of the three core quartets. -/
def quintetCode : Fin 3 → Fin 5 → Fin 4 → Fin 3 :=
  ![ ![ ![2,2,2,2], ![1,1,2,2], ![0,0,2,2], ![0,0,1,1], ![0,0,0,0] ],
     ![ ![2,2,2,1], ![0,2,1,1], ![1,2,0,1], ![1,1,0,2], ![1,0,0,0] ],
     ![ ![2,2,2,0], ![2,0,0,0], ![2,1,1,0], ![1,1,1,2], ![0,1,1,1] ] ]


/-- Literal cores after removal of anchor leaf 0. -/
def coreSyntax : Fin 3 → BTree (Fin 5) :=
  ![.fork (.leaf 1) (.fork (.leaf 2) (.leaf 3)),
    .fork (.leaf 2) (.fork (.leaf 1) (.leaf 3)),
    .fork (.leaf 3) (.fork (.leaf 1) (.leaf 2))]

def edgePath : Fin 5 → List Bool := ![[], [false], [true], [true,false], [true,true]]

def localSyntax (t : Fin 3) (e : Fin 5) : BTree (Fin 5) :=
  decorate (fun p => if p = edgePath e then [4] else []) (coreSyntax t)

def leafSet {α : Type*} [DecidableEq α] : BTree α → Finset α
  | .leaf a => {a}
  | .fork a b => leafSet a ∪ leafSet b

def clusterSets {α : Type*} [DecidableEq α] : BTree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .fork a b => insert (leafSet a ∪ leafSet b) (clusterSets a ∪ clusterSets b)

/-- Some actual edge has a,b on one side and c,d on the other. -/
def separated (tree : BTree (Fin 5)) (a b c d : Fin 5) : Bool :=
  decide (∃ C ∈ clusterSets tree,
    ((a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨
     (c ∈ C ∧ d ∈ C ∧ a ∉ C ∧ b ∉ C)))

def observedCode (tree : BTree (Fin 5)) (a b c d : Fin 5) : Fin 3 :=
  if separated tree a b c d then 0 else if separated tree a c b d then 1 else 2

def armLabels : Fin 4 → Fin 4 → Fin 5 :=
  ![![0,1,2,4], ![0,1,3,4], ![0,2,3,4], ![1,2,3,4]]

/-- A fully explicit nonnegative weighted example. -/
def exampleArm (a : Fin 4) (q : Fin 3) : ℚ :=
  if q = (![0,1,2,2] : Fin 4 → Fin 3) a then 0 else (![2,3,5,7] : Fin 4 → ℚ) a

structure CoreProfile (ι : Type*) where
  central : Fin 3
  arms : ι → Fin 4 → Fin 3
  admissible : ∀ i, ∃ e : Fin 5, ∀ a, arms i a = quintetCode central e a

def armCost {ι : Type*} (w : ι → Fin 4 → Fin 3 → ℚ)
    (i : ι) (t : Fin 3) (e : Fin 5) : ℚ :=
  ∑ a : Fin 4, w i a (quintetCode t e a)

noncomputable def conditionalBound {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (t : Fin 3) : ℚ :=
  center t + ∑ i, minimum (armCost w i t)

noncomputable def coreBound {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) : ℚ :=
  minimum (conditionalBound center w)

def profileCost {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) : ℚ :=
  center p.central + ∑ i, ∑ a, w i a (p.arms i a)

noncomputable def normalized {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℚ) (a : α) : ℚ := f a - minimum f

noncomputable def independentCost {σ α : Type*} [Fintype σ] [Fintype α]
    [Nonempty α] (w : σ → α → ℚ) : ℚ := ∑ q, minimum (w q)

def totalCost {σ α : Type*} [Fintype σ] (w : σ → α → ℚ) (p : σ → α) : ℚ :=
  ∑ q, w q (p q)

/-- A support is selected by core C exactly when at most one label is outside C. -/
def selected {α : Type*} [DecidableEq α] (C Q : Finset α) : Prop :=
  (Q \ C).card ≤ 1

instance {α : Type*} [DecidableEq α] (C Q : Finset α) : Decidable (selected C Q) := by
  unfold selected
  infer_instance

noncomputable def selectedOptimum {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (C : Finset α) : ℚ :=
  minimum (fun t => ∑ Q ∈ supports, if selected C Q then cost t Q else 0)

/-- The only other four-cores affected by editing quartet K remove one element
of K and add one element outside K. -/
def replacement {α : Type*} [DecidableEq α]
    (K : Finset α) (a x : α) : Finset α := insert x (K.erase a)

end CoreBounds

namespace CoreBounds

def placementBucket {α : Type*} [DecidableEq α]
    (outside : List α) (loc : α → List Bool) (p : List Bool) : List α :=
  outside.filter (fun x => decide (loc x = p))

def singleBucket {α : Type*} (x : α) (p q : List Bool) : List α :=
  if q = p then [x] else []

def insertAt {α : Type*} (x : α) : List Bool → BTree α → BTree α
  | [], t => .fork (.leaf x) t
  | false :: p, .fork a b => .fork (insertAt x p a) b
  | true :: p, .fork a b => .fork a (insertAt x p b)
  | _ :: _, .leaf a => .leaf a

/-- Literal uniqueness and exact coverage: retaining any one label leaves
exactly that leaf if it belongs to C, and leaves nothing otherwise. -/
def UniqueOn {α : Type*} [DecidableEq α] (t : BTree α) (C : Finset α) : Prop :=
  ∀ x, prune (fun y => decide (y = x)) t =
    if x ∈ C then some (.leaf x) else none

end CoreBounds

namespace CoreBoundsChallenge
open CoreBounds
open scoped BigOperators

theorem minimum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (a : α) :
    minimum f ≤ f a := by
  sorry

theorem minimum_attained {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∃ a, f a = minimum f := by
  sorry

theorem minimum_mono {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℚ) (h : ∀ a, f a ≤ g a) : minimum f ≤ minimum g := by
  sorry

theorem conditional_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    conditionalBound center w p.central ≤ profileCost center w p := by
  sorry

theorem conditional_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (t : Fin 3) :
    ∃ p : CoreProfile ι, p.central = t ∧
      profileCost center w p = conditionalBound center w t := by
  sorry

theorem four_core_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    coreBound center w ≤ profileCost center w p := by
  sorry

theorem four_core_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) :
    ∃ p : CoreProfile ι, profileCost center w p = coreBound center w := by
  sorry

theorem normalized_nonnegative {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℚ) (a : α) : 0 ≤ normalized f a := by
  sorry

theorem normalization_identity {σ α : Type*} [Fintype σ] [Fintype α]
    [Nonempty α] (w : σ → α → ℚ) (p : σ → α) :
    totalCost w p = independentCost w + totalCost (fun q => normalized (w q)) p := by
  sorry

theorem exclusion_sound {ι σ : Type*} [Fintype ι] [Fintype σ]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ)
    (p : CoreProfile ι) (remainder : σ → ℚ) (base budget : ℚ) (t : Fin 3)
    (hnonneg : ∀ q, 0 ≤ remainder q)
    (hfeasible : base + profileCost center w p + ∑ q, remainder q ≤ budget)
    (hcut : budget < base + conditionalBound center w t) : p.central ≠ t := by
  sorry

theorem finite_penalty_excludes {σ : Type*} [Fintype σ] [DecidableEq σ]
    (cost : σ → ℚ) (budget : ℚ) (q : σ)
    (hnonneg : ∀ s, 0 ≤ cost s) (hpenalty : budget < cost q) :
    budget < ∑ s, cost s := by
  sorry

theorem independent_insertions_exact {κ ι ε : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [Fintype ε] [Nonempty ε]
    (core : κ → ℚ) (localCost : ι → κ → ε → ℚ) :
    ∃ k : κ, ∃ e : ι → ε,
      (core k + ∑ i, localCost i k (e i)) =
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ∧
      ∀ k' (e' : ι → ε),
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ≤
          core k' + ∑ i, localCost i k' (e' i) := by
  sorry

theorem example_arm_table : ∀ t : Fin 3, ∀ e : Fin 5,
    armCost (fun _ : Unit => exampleArm) () t e =
      (![![5,2,3,15,15], ![12,15,17,7,17], ![12,17,14,7,12]] :
        Fin 3 → Fin 5 → ℚ) t e := by
  sorry

theorem example_arm_minimum (t : Fin 3) :
    minimum (armCost (fun _ : Unit => exampleArm) () t) =
      if t = 0 then 2 else 7 := by
  sorry

theorem example_conditional {ι : Type*} [Fintype ι] (M : ℚ) (t : Fin 3) :
    conditionalBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) t =
      if t = 0 then 2 * (Fintype.card ι : ℚ) else M + 7 * (Fintype.card ι : ℚ) := by
  sorry

theorem example_exact {ι : Type*} [Fintype ι] (M : ℚ) (hM : 0 ≤ M) :
    coreBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) = 2 * (Fintype.card ι : ℚ) := by
  sorry

theorem selected_mono {α : Type*} [DecidableEq α]
    (C D Q : Finset α) (hCD : C ⊆ D) (hQ : selected C Q) : selected D Q := by
  sorry

theorem core_hierarchy {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (C D : Finset α)
    (hCD : C ⊆ D) (hnonneg : ∀ t Q, 0 ≤ cost t Q) :
    selectedOptimum supports cost C ≤ selectedOptimum supports cost D := by
  sorry

theorem full_core_exact {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (U : Finset α)
    (hsub : ∀ Q ∈ supports, Q ⊆ U) :
    selectedOptimum supports cost U = minimum (fun t => ∑ Q ∈ supports, cost t Q) := by
  sorry

theorem replacement_injective {α : Type*} [DecidableEq α]
    (K : Finset α) (a b x y : α)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∉ K) (hy : y ∉ K)
    (heq : replacement K a x = replacement K b y) : a = b ∧ x = y := by
  sorry

theorem replacement_not_center {α : Type*} [DecidableEq α]
    (K : Finset α) (a x : α) (ha : a ∈ K) (hx : x ∉ K) :
    replacement K a x ≠ K := by
  sorry

theorem update_neighborhood_count (outside : ℕ) :
    Fintype.card (Option (Fin 4 × Fin outside)) = 4 * outside + 1 := by
  sorry

theorem selected_sum_update_locality {α τ : Type*} [DecidableEq α]
    (supports : Finset (Finset α)) (C K : Finset α)
    (cost newCost : τ → Finset α → ℚ) (t : τ)
    (houtside : ¬ selected C K)
    (hunchanged : ∀ Q, Q ≠ K → cost t Q = newCost t Q) :
    (∑ Q ∈ supports, if selected C Q then cost t Q else 0) =
      ∑ Q ∈ supports, if selected C Q then newCost t Q else 0 := by
  sorry

theorem prune_graft {α : Type*} (keep : α → Bool) (xs : List α)
    (t u : BTree α) (ht : prune keep t = some u) :
    prune keep (graft xs t) = some (graft (xs.filter keep) u) := by
  sorry

theorem prune_decorate {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α) (ht : allLeaves keep t) :
    prune keep (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter keep) t) := by
  sorry

theorem simultaneous_restriction {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket single : List Bool → List α)
    (ht : allLeaves keep t)
    (hfilter : ∀ p, (bucket p).filter keep = single p) :
    prune keep (decorate bucket t) = some (decorate single t) := by
  sorry

theorem node_paths_count {α : Type*} (t : BTree α) :
    (nodePaths t).length + 1 = 2 * leafCount t := by
  sorry

theorem prune_composes {α : Type*} (keep₁ keep₂ : α → Bool) (t : BTree α) :
    (prune keep₁ t).bind (prune keep₂) =
      prune (fun a => keep₁ a && keep₂ a) t := by
  sorry

theorem allLeaves_mono {α : Type*} (p q : α → Bool) (t : BTree α)
    (h : ∀ a, p a = true → q a = true) (ht : allLeaves p t) : allLeaves q t := by
  sorry

theorem filter_core_or_eq {α : Type*} [DecidableEq α] (core : α → Bool)
    (x : α) (xs : List α) (h : ∀ y ∈ xs, core y = false) :
    xs.filter (fun y => core y || decide (y = x)) =
      xs.filter (fun y => decide (y = x)) := by
  sorry

theorem one_outside_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (bucket : List Bool → List α) (x : α)
    (ht : allLeaves core t) (hb : ∀ p y, y ∈ bucket p → core y = false) :
    prune (fun y => core y || decide (y = x)) (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter (fun y => decide (y = x))) t) := by
  sorry

theorem literal_quintet_table : ∀ t : Fin 3, ∀ e : Fin 5, ∀ a : Fin 4,
    observedCode (localSyntax t e)
      (armLabels a 0) (armLabels a 1) (armLabels a 2) (armLabels a 3) =
        quintetCode t e a := by
  sorry

theorem literal_center_preserved : ∀ t : Fin 3, ∀ e : Fin 5,
    observedCode (localSyntax t e) 0 1 2 3 = t := by
  sorry

theorem eq_filter_of_not_mem {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hx : x ∉ xs) :
    xs.filter (fun y => decide (y = x)) = [] := by
  sorry

theorem eq_filter_of_nodup {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hnd : xs.Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => decide (y = x)) = [x] := by
  sorry

theorem double_filter_eq {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (p : α → Bool) :
    (xs.filter p).filter (fun y => decide (y = x)) =
      if p x then xs.filter (fun y => decide (y = x)) else [] := by
  sorry

theorem placement_bucket_filter {α : Type*} [DecidableEq α]
    (outside : List α) (loc : α → List Bool) (x : α)
    (hnd : outside.Nodup) (hx : x ∈ outside) (p : List Bool) :
    (placementBucket outside loc p).filter (fun y => decide (y = x)) =
      singleBucket x (loc x) p := by
  sorry

theorem decorate_empty {α : Type*} (t : BTree α) :
    decorate (fun _ => []) t = t := by
  sorry

theorem decorate_single {α : Type*} (x : α) (p : List Bool) (t : BTree α) :
    decorate (singleBucket x p) t = insertAt x p t := by
  sorry

theorem placement_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) :
    prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t) = some (insertAt x (loc x) t) := by
  sorry

theorem prune_graft_forbidden {α : Type*} (keep : α → Bool)
    (xs : List α) (t : BTree α) (h : ∀ x ∈ xs, keep x = false) :
    prune keep (graft xs t) = prune keep t := by
  sorry

theorem prune_decorate_forbidden {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α)
    (h : ∀ p x, x ∈ bucket p → keep x = false) :
    prune keep (decorate bucket t) = prune keep t := by
  sorry

theorem prune_eq_none {α : Type*} [DecidableEq α] (x : α) (t : BTree α)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) :
    prune (fun y => decide (y = x)) t = none := by
  sorry

theorem inserted_label_unique {α : Type*} [DecidableEq α]
    (x : α) (t : BTree α) (p : List Bool)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) (hp : p ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (insertAt x p t) = some (.leaf x) := by
  sorry

theorem placement_outside_unique {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) (hp : loc x ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (decorate (placementBucket outside loc) t) =
      some (.leaf x) := by
  sorry

theorem placement_unique {α : Type*} [DecidableEq α]
    (C : Finset α) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (ht : allLeaves (fun y => decide (y ∈ C)) t) (hu : UniqueOn t C)
    (hout : ∀ y ∈ outside, y ∉ C) (hnd : outside.Nodup)
    (hp : ∀ y ∈ outside, loc y ∈ nodePaths t) :
    UniqueOn (decorate (placementBucket outside loc) t) (C ∪ outside.toFinset) := by
  sorry

theorem placement_objective {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (cost : α → Option (BTree α) → ℚ)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) :
    (∑ x ∈ outside.toFinset, cost x (prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t))) =
    ∑ x ∈ outside.toFinset, cost x (some (insertAt x (loc x) t)) := by
  sorry

end CoreBoundsChallenge
