import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace MaximumDefinedLCAsChallenge

abbrev Pair (X : Type) := Finset X

def pair {X : Type} [DecidableEq X] (x y : X) : Pair X := {x, y}

def leafPairs (X : Type) [Fintype X] [DecidableEq X] : Finset (Pair X) :=
  Finset.univ.powersetCard 2

structure Triple (X : Type) where
  x : X
  y : X
  z : X
  deriving DecidableEq

def Triple.swap {X : Type} (t : Triple X) : Triple X := ⟨t.y, t.x, t.z⟩

def Triple.valid {X : Type} (t : Triple X) : Prop :=
  t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z

def Triple.support {X : Type} [DecidableEq X] (anchored : Bool) (t : Triple X) :
    Finset (Pair X) :=
  if anchored then {pair t.x t.y, pair t.x t.z}
  else {pair t.x t.y, pair t.x t.z, pair t.y t.z}

structure Instance (X : Type) where
  anchored : Bool
  required : Finset (Triple X)
  forbidden : Finset (Triple X)

def Instance.valid {X : Type} [DecidableEq X] (I : Instance X) : Prop :=
  ∀ t ∈ I.required ∪ I.forbidden, t.valid

def Instance.requiredPairs {X : Type} [DecidableEq X] (I : Instance X) : Finset (Pair X) :=
  I.required.biUnion (Triple.support I.anchored)

def Instance.optionalPairs {X : Type} [DecidableEq X] (I : Instance X) : Finset (Pair X) :=
  I.forbidden.biUnion (Triple.support I.anchored) \ I.requiredPairs

structure Network (X : Type) where
  vertices : ℕ
  arc : Fin vertices → Fin vertices → Prop
  leaf : X → Fin vertices
  injectiveLeaf : Function.Injective leaf

def Network.below {X : Type} (N : Network X) (v u : Fin N.vertices) : Prop :=
  Relation.ReflTransGen N.arc u v

def Network.valid {X : Type} (N : Network X) : Prop :=
  (∀ u v, N.arc u v → ¬ N.below u v) ∧
  (∃! root, ∀ u, ¬ N.arc u root) ∧
  (∀ v, (∀ u, ¬ N.arc v u) ↔ ∃ x, N.leaf x = v) ∧
  (∀ v, (∃! child, N.arc v child) → ∃ p q, p ≠ q ∧ N.arc p v ∧ N.arc q v)

def Network.commonAncestor {X : Type} (N : Network X) (p : Pair X)
    (v : Fin N.vertices) : Prop :=
  ∀ x ∈ p, N.below (N.leaf x) v

def Network.isLca {X : Type} (N : Network X) (p : Pair X) (v : Fin N.vertices) : Prop :=
  N.commonAncestor p v ∧
    ∀ u, N.commonAncestor p u → N.below u v → u = v

def Network.uniqueAt {X : Type} (N : Network X) (p : Pair X) (v : Fin N.vertices) : Prop :=
  N.isLca p v ∧ ∀ u, N.isLca p u → u = v

def Network.uniquePair {X : Type} (N : Network X) (p : Pair X) : Prop :=
  ∃ v, N.uniqueAt p v

noncomputable def Network.ambiguous {X : Type} [Fintype X] [DecidableEq X]
    (N : Network X) : Finset (Pair X) := by
  classical
  exact (leafPairs X).filter (fun p => ¬ N.uniquePair p)

def Network.displays {X : Type} [DecidableEq X] (N : Network X)
    (anchored : Bool) (t : Triple X) : Prop :=
  ∃ v u, N.uniqueAt (pair t.x t.y) v ∧ N.uniqueAt (pair t.x t.z) u ∧
    N.below v u ∧ v ≠ u ∧ (anchored = true ∨ N.uniqueAt (pair t.y t.z) u)

def Network.agrees {X : Type} [DecidableEq X] (N : Network X) (I : Instance X) : Prop :=
  (∀ t ∈ I.required, N.displays I.anchored t) ∧
  (∀ t ∈ I.forbidden, ¬ N.displays I.anchored t)

abbrev Symbol (X : Type) := Sum X (Pair X)

def activeSymbol {X : Type} (S : Finset (Pair X)) : Symbol X → Prop
  | .inl _ => True
  | .inr p => p ∈ S

def Closed {X : Type} [DecidableEq X] (I : Instance X) (S : Finset (Pair X))
    (r : Symbol X → Symbol X → Prop) : Prop :=
  (∀ p, r p p) ∧
  (∀ p q t, r p q → r q t → r p t) ∧
  (∀ p ∈ S, ∀ x ∈ p, r (.inl x) (.inr p)) ∧
  (∀ p ∈ S, ∀ q, activeSymbol S q →
    (∀ x ∈ p, r (.inl x) q) → r (.inr p) q) ∧
  (∀ t ∈ I.required,
    let p := Sum.inr (pair t.x t.y)
    let q := Sum.inr (pair t.x t.z)
    let w := Sum.inr (pair t.y t.z)
    r p q ∧ (I.anchored = true ∨ (r q w ∧ r w q))) ∧
  (∀ t ∈ I.forbidden, t.support I.anchored ⊆ S →
    let p := Sum.inr (pair t.x t.y)
    let q := Sum.inr (pair t.x t.z)
    let w := Sum.inr (pair t.y t.z)
    r p q → (I.anchored = true ∨ (r q w ∧ r w q)) → r q p)

def Forced {X : Type} [DecidableEq X] (I : Instance X) (S : Finset (Pair X))
    (p q : Symbol X) : Prop :=
  ∀ r, Closed I S r → r p q

def Admissible {X : Type} [DecidableEq X] (I : Instance X) (S : Finset (Pair X)) : Prop :=
  (∀ x y, x ≠ y → ¬ Forced I S (.inl x) (.inl y)) ∧
  (∀ t ∈ I.required, ¬ Forced I S (.inr (pair t.x t.z)) (.inr (pair t.x t.y)))

def Feasible {X : Type} [Fintype X] [DecidableEq X] (I : Instance X)
    (U : Finset (Pair X)) : Prop :=
  ∃ N : Network X, N.valid ∧ N.agrees I ∧
    ∀ p ∈ (leafPairs X \ I.optionalPairs) ∪ U, N.uniquePair p

def Conflict {X : Type} [Fintype X] [DecidableEq X] (I : Instance X)
    (C : Finset (Pair X)) : Prop :=
  C ⊆ I.optionalPairs ∧ ¬ Feasible I C ∧
    ∀ U, U ⊂ C → Feasible I U

inductive GadgetLeaf (m : ℕ) where
  | x
  | b
  | v (i : Fin m)
  | z (i : Fin m)
  | c (i : Fin m)
  | d (i : Fin m)
  deriving DecidableEq, Fintype

abbrev Edges (m : ℕ) := Finset (Fin m × Fin m)

def Covers {m : ℕ} (E : Edges m) (C : Finset (Fin m)) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

def reduction {m : ℕ} (E : Edges m) (anchored : Bool) : Instance (GadgetLeaf m) :=
  let locals : Finset (Triple (GadgetLeaf m)) :=
    Finset.univ.biUnion fun i : Fin m =>
      {⟨.x, .b, .z i⟩, ⟨.v i, .c i, .z i⟩, ⟨.b, .c i, .z i⟩,
       ⟨.v i, .d i, .b⟩, ⟨.z i, .d i, .b⟩}
  let adjacent : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun e : Fin m × Fin m => e.1.val + 1 = e.2.val)
  let chain : Finset (Triple (GadgetLeaf m)) :=
    adjacent.image fun e => ⟨.x, .z e.1, .z e.2⟩
  let edgeTriples : Finset (Triple (GadgetLeaf m)) :=
    E.biUnion fun e => {⟨.v e.1, .z e.1, .v e.2⟩, ⟨.z e.1, .b, .v e.2⟩}
  let required := locals ∪ chain ∪ edgeTriples
  let forbidden : Finset (Triple (GadgetLeaf m)) :=
    (Finset.univ.image fun i : Fin m => ⟨.x, .v i, .z i⟩) ∪
    (E.image fun e => ⟨.x, .v e.1, .v e.2⟩)
  ⟨anchored, if anchored then required ∪ required.image Triple.swap else required, forbidden⟩


/-- Least-preorder success constructs a network with exactly the chosen unique pairs. -/
theorem preorder_characterization (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid) (S : Finset (Pair X))
    (selected : I.requiredPairs ⊆ S) (pairs : S ⊆ leafPairs X) :
    Admissible I S ↔
      ∃ N : Network X, N.valid ∧ N.agrees I ∧ N.ambiguous = leafPairs X \ S := by
  sorry

/-- Any agreement can preserve all the original unique pairs and add the mandatory ones. -/
theorem normalize_omissions (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid)
    (N : Network X) (hN : N.valid) (agree : N.agrees I) :
    ∃ M : Network X, M.valid ∧ M.agrees I ∧
      M.ambiguous ⊆ N.ambiguous ∩ I.optionalPairs := by
  sorry

theorem omissions_hit_conflicts (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid) (D : Finset (Pair X))
    (optional : D ⊆ I.optionalPairs) :
    Feasible I (I.optionalPairs \ D) ↔
      ∀ C, Conflict I C → ∃ p ∈ D, p ∈ C := by
  sorry

/-- A network agreeing with the graph gadget induces a cover on optional pairs. -/
theorem reduction_forces_cover (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (N : Network (GadgetLeaf m))
    (hN : N.valid) (agree : N.agrees (reduction E anchored)) :
    ∃ C : Finset (Fin m), Covers E C ∧
      ∀ i, (i ∈ C ↔ pair GadgetLeaf.x (.v i) ∈ N.ambiguous) := by
  sorry

/-- The spine construction realizes precisely the omitted pairs of a cover. -/
theorem cover_gives_agreement (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (C : Finset (Fin m)) (cover : Covers E C) :
    ∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous = C.image (fun i => pair GadgetLeaf.x (.v i)) := by
  sorry

/-- The threshold and optimum are preserved by the reduction. -/
theorem reduction_preserves_budget (m : ℕ) (E : Edges m)
    (ordered : ∀ e ∈ E, e.1 < e.2) (anchored : Bool) (k : ℕ) :
    (∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous.card ≤ k) ↔
    (∃ C : Finset (Fin m), Covers E C ∧ C.card ≤ k) := by
  sorry

end MaximumDefinedLCAsChallenge
