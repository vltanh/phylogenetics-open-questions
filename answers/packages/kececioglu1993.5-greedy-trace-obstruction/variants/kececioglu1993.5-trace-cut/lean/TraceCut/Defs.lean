import Mathlib

/-!
The theorem-free data for a three-sequence maximum-weight-trace instance.

Rows are
  L₀ ... Lₙ₋₁, spacerL, anchorL;
  anchorR, spacerR, R₀ ... Rₙ₋₁;
  bridge.
Only the pairs (Lᵢ,Rᵢ), (anchorL,bridge), (anchorR,bridge) carry weight.
The two spacers matter for the source paper's immediate-successor convention.
-/

namespace TraceCut

inductive Row where
  | left | right | bridge
  deriving DecidableEq, Fintype

inductive Vertex (n : ℕ) where
  | left (i : Fin n)
  | right (i : Fin n)
  | spacerLeft | spacerRight | anchorLeft | anchorRight | bridge
  deriving DecidableEq, Fintype

def row {n : ℕ} : Vertex n → Row
  | .left _ | .spacerLeft | .anchorLeft => .left
  | .right _ | .spacerRight | .anchorRight => .right
  | .bridge => .bridge

def position {n : ℕ} : Vertex n → ℕ
  | .left i => i.val
  | .right i => i.val + 2
  | .spacerLeft => n
  | .anchorLeft => n + 1
  | .anchorRight | .bridge => 0
  | .spacerRight => 1

def ImmediatelyBefore {n : ℕ} (u v : Vertex n) : Prop :=
  row u = row v ∧ position u + 1 = position v

def Before {n : ℕ} (u v : Vertex n) : Prop :=
  row u = row v ∧ position u < position v

inductive Edge (n : ℕ) where
  | good (i : Fin n)
  | leftAnchor | rightAnchor
  deriving DecidableEq, Fintype

def endpoints {n : ℕ} : Edge n → Vertex n × Vertex n
  | .good i => (.left i, .right i)
  | .leftAnchor => (.anchorLeft, .bridge)
  | .rightAnchor => (.anchorRight, .bridge)

def edgeWeight {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) : Edge n → ℕ
  | .good i => p i
  | .leftAnchor => a
  | .rightAnchor => b

def neighbors {n : ℕ} : Vertex n → Finset (Vertex n)
  | .left i => {.right i}
  | .right i => {.left i}
  | .spacerLeft | .spacerRight => ∅
  | .anchorLeft | .anchorRight => {.bridge}
  | .bridge => {.anchorLeft, .anchorRight}

/-- Edges between any fixed ordered pair of rows form an increasing matching. -/
def PairwiseCompatible (n : ℕ) : Prop :=
  ∀ e f : Edge n,
    row (endpoints e).1 = row (endpoints f).1 →
    row (endpoints e).2 = row (endpoints f).2 →
    ((position (endpoints e).1 < position (endpoints f).1 ↔
      position (endpoints e).2 < position (endpoints f).2) ∧
     ((endpoints e).1 = (endpoints f).1 ↔ (endpoints e).2 = (endpoints f).2))

/-- A genuine column-rank description of a complete alignment of the three rows.
Empty columns are harmless and may be deleted. Every vertex appears once.
-/
structure Alignment (n : ℕ) where
  leftRank : Fin n → ℕ
  rightRank : Fin n → ℕ
  spacerLeftRank : ℕ
  spacerRightRank : ℕ
  anchorLeftRank : ℕ
  anchorRightRank : ℕ
  bridgeRank : ℕ
  left_strict : StrictMono leftRank
  right_strict : StrictMono rightRank
  left_before_spacer : ∀ i, leftRank i < spacerLeftRank
  spacer_before_left_anchor : spacerLeftRank < anchorLeftRank
  right_anchor_before_spacer : anchorRightRank < spacerRightRank
  spacer_before_right : ∀ i, spacerRightRank < rightRank i

def rank {n : ℕ} (A : Alignment n) : Vertex n → ℕ
  | .left i => A.leftRank i
  | .right i => A.rightRank i
  | .spacerLeft => A.spacerLeftRank
  | .spacerRight => A.spacerRightRank
  | .anchorLeft => A.anchorLeftRank
  | .anchorRight => A.anchorRightRank
  | .bridge => A.bridgeRank

def Realized {n : ℕ} (A : Alignment n) (e : Edge n) : Prop :=
  rank A (endpoints e).1 = rank A (endpoints e).2

def total {n : ℕ} (p : Fin n → ℕ) : ℕ := ∑ i, p i

def goodsScore {n : ℕ} (p : Fin n → ℕ) (A : Alignment n) : ℕ :=
  ∑ i, if A.leftRank i = A.rightRank i then p i else 0

def score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (A : Alignment n) : ℕ :=
  goodsScore p A +
    (if A.anchorLeftRank = A.bridgeRank then a else 0) +
    (if A.anchorRightRank = A.bridgeRank then b else 0)

def optimumFormula {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) : ℕ :=
  max (a + b) (total p + max a b)

def SmallGoods {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) : Prop :=
  ∀ i, p i < a ∧ p i < b

/-- At a burn frontier the two connected components of exposed vertices. -/
inductive Component where
  | left | anchors
  deriving DecidableEq, Fintype

def exposedComponent {n : ℕ} (i : Fin n) : Component → Finset (Vertex n)
  | .left => {.left i}
  | .anchors => {.anchorRight, .bridge}

/-- The source's X*: exposed vertices plus their still-future matched neighbors. -/
def extendedComponent {n : ℕ} (i : Fin n) : Component → Finset (Vertex n)
  | .left => {.left i, .right i}
  | .anchors => {.anchorRight, .bridge, .anchorLeft}

def ComponentArc {n : ℕ} (R : Vertex n → Vertex n → Prop)
    (i : Fin n) (c d : Component) : Prop :=
  ∃ u ∈ extendedComponent i c, ∃ v ∈ extendedComponent i d, R u v

/-- All nonempty connected columns in a burn frontier. -/
inductive FrontChoice where
  | left | right | bridge | rightBridge
  deriving DecidableEq, Fintype

def frontColumn {n : ℕ} (i : Fin n) : FrontChoice → Finset (Vertex n)
  | .left => {.left i}
  | .right => {.anchorRight}
  | .bridge => {.bridge}
  | .rightBridge => {.anchorRight, .bridge}

def Cuts {n : ℕ} (C : Finset (Vertex n)) (u v : Vertex n) : Prop :=
  (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)

instance {n : ℕ} (C : Finset (Vertex n)) (u v : Vertex n) : Decidable (Cuts C u v) := by
  unfold Cuts
  infer_instance

/-- Literal weight of unprocessed input edges destroyed by the next column.
The active goods have index at least i; all smaller left endpoints were output.
-/
def frontCut {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (i : Fin n) (c : FrontChoice) : ℕ :=
  (∑ j, if Cuts (frontColumn i c) (.left j) (.right j) ∧ i ≤ j then p j else 0) +
  (if Cuts (frontColumn i c) .anchorLeft .bridge then a else 0) +
  (if Cuts (frontColumn i c) .anchorRight .bridge then b else 0)

def MinimumColumn {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (i : Fin n) (c : FrontChoice) : Prop :=
  ∀ d, frontCut p a b i c ≤ frontCut p a b i d

inductive AnchorChoice where
  | left | right | bridge | leftRight | leftBridge | rightBridge | all
  deriving DecidableEq, Fintype

def anchorColumn {n : ℕ} : AnchorChoice → Finset (Vertex n)
  | .left => {.anchorLeft}
  | .right => {.anchorRight}
  | .bridge => {.bridge}
  | .leftRight => {.anchorLeft, .anchorRight}
  | .leftBridge => {.anchorLeft, .bridge}
  | .rightBridge => {.anchorRight, .bridge}
  | .all => {.anchorLeft, .anchorRight, .bridge}

def anchorCut (a b : ℕ) (c : AnchorChoice) : ℕ :=
  (if Cuts (anchorColumn (n := 0) c) .anchorLeft .bridge then a else 0) +
  (if Cuts (anchorColumn (n := 0) c) .anchorRight .bridge then b else 0)

def MinimumAnchor (a b : ℕ) (c : AnchorChoice) : Prop :=
  ∀ d, anchorCut a b c ≤ anchorCut a b d

/-- An implementation of the least-cut source choice. Ties prefer `left`.
The theorem proves that ties never affect the adverse examples. -/
def chooseColumn (p a b : ℕ) : FrontChoice :=
  if p ≤ a ∧ p ≤ b then .left else if a ≤ b then .rightBridge else .right

/-- The policy's prefix until all goods have been consumed, or it first leaves
the burn frontier. This is not a replacement definition of the optimization task.
-/
def burnPrefix (a b : ℕ) : List ℕ → List FrontChoice
  | [] => []
  | p :: ps =>
    let c := chooseColumn p a b
    if c = .left then .left :: burnPrefix a b ps else [c]

def greedyAlignment (n : ℕ) : Alignment n where
  leftRank i := i.val
  rightRank i := n + 3 + i.val
  spacerLeftRank := n
  spacerRightRank := n + 2
  anchorLeftRank := n + 1
  anchorRightRank := n + 1
  bridgeRank := n + 1
  left_strict := by intro i j h; exact h
  right_strict := by intro i j h; dsimp; omega
  left_before_spacer := by intro i; exact i.isLt
  spacer_before_left_anchor := by omega
  right_anchor_before_spacer := by omega
  spacer_before_right := by intro i; omega

def leftWitness (n : ℕ) : Alignment n where
  leftRank i := i.val + 2
  rightRank i := i.val + 2
  spacerLeftRank := n + 2
  spacerRightRank := 1
  anchorLeftRank := n + 3
  anchorRightRank := 0
  bridgeRank := n + 3
  left_strict := by intro i j h; dsimp; omega
  right_strict := by intro i j h; dsimp; omega
  left_before_spacer := by intro i; have := i.isLt; omega
  spacer_before_left_anchor := by omega
  right_anchor_before_spacer := by omega
  spacer_before_right := by intro i; omega

def rightWitness (n : ℕ) : Alignment n where
  leftRank i := i.val + 2
  rightRank i := i.val + 2
  spacerLeftRank := n + 2
  spacerRightRank := 1
  anchorLeftRank := n + 3
  anchorRightRank := 0
  bridgeRank := 0
  left_strict := by intro i j h; dsimp; omega
  right_strict := by intro i j h; dsimp; omega
  left_before_spacer := by intro i; have := i.isLt; omega
  spacer_before_left_anchor := by omega
  right_anchor_before_spacer := by omega
  spacer_before_right := by intro i; omega

end TraceCut
