module

public import SequenceQuartets.GraphDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

/-- The profile gives a condition on the single displayed cherry, or on the single missing cherry. -/
def Profile {A : Type*} (one two : A → A → A → Prop) (P Q R : Prop) (x y z : A) : Prop :=
  (P ∧ ¬ Q ∧ ¬ R ∧ one x y z) ∨
  (Q ∧ ¬ P ∧ ¬ R ∧ one y x z) ∨
  (R ∧ ¬ P ∧ ¬ Q ∧ one z x y) ∨
  (¬ P ∧ Q ∧ R ∧ two x y z) ∨
  (¬ Q ∧ P ∧ R ∧ two y x z) ∨
  (¬ R ∧ P ∧ Q ∧ two z x y)

/-- Compare each pair feature against the network's parent-choice trees. -/
def Fits {A : Type*} (N : RootedNetwork V E X) (F : X → X → A)
    (one two : A → A → A → Prop) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    Profile one two (supports N {a, b} c) (supports N {a, c} b) (supports N {b, c} a)
      (F a b) (F a c) (F b c)

/-- Every channel of a pair is within r. -/
def Near (r : ℝ) (x y : J → ℝ) : Prop := ∀ i, |x i - y i| ≤ r

def Accurate (r : ℝ) (S F : X → X → J → ℝ) : Prop :=
  ∀ a b, Near r (S a b) (F a b)

def One (δ : Option ℝ) (x y z : J → ℝ) : Prop :=
  y = z ∧ ∀ r ∈ δ, ∃ i, 4*r < |x i - y i|

def Two (δ : Option ℝ) (p : J) (x y z : J → ℝ) : Prop :=
  x p ≤ y p ∧ x p ≤ z p ∧
  ∀ r ∈ δ, x p + 4*r < y p ∧ x p + 4*r < z p ∧ ∃ i, 4*r < |y i - z i|

/-- A missing radius keeps only the weak constraints. A radius requests separation. -/
def Model (N : RootedNetwork V E X) (F : X → X → J → ℝ) (p : J) (δ : Option ℝ) : Prop :=
  Fits N F (One δ) (Two δ p)

/-- Point estimate of support of the first pair. -/
def point (p : J) (r : ℝ) (x y z : J → ℝ) : Prop :=
  Near (2*r) y z ∨ (¬ Near (2*r) x y ∧ ¬ Near (2*r) x z ∧ (y p < x p ∨ z p < x p))

/-- Necessary support when the confidence region holds. -/
def required (p : J) (r : ℝ) (x y z : J → ℝ) : Prop :=
  ¬ Near (2*r) x y ∧ ¬ Near (2*r) x z ∧ (y p + 2*r < x p ∨ z p + 2*r < x p)

/-- Possible support under a conservative relaxation of the confidence region. -/
def possible (p : J) (r : ℝ) (x y z : J → ℝ) : Prop :=
  Near (2*r) y z ∨ y p ≤ x p + 2*r ∨ z p ≤ x p + 2*r

/-- Each orientation of the pair gives a candidate witness. -/
def call (rule : (J → ℝ) → (J → ℝ) → (J → ℝ) → Prop) (S : X → X → J → ℝ)
    (P : Finset X) (c : X) : Prop :=
  ∃ a b, P = {a, b} ∧ rule (S a b) (S a c) (S b c)

def inference (p : J) (r : ℝ) (S : X → X → J → ℝ) : Finset X → QuartetClass X :=
  resolve (call (point p r) S)

/-- Compatible quartet classes from bounds on rooted triple support. -/
def admissible (L U : Finset X → X → Prop) (q : Finset X) : QuartetClass X → Prop
  | .tree s => s ∈ treesOn q ∧ retains U s ∧ ∀ t ∈ treesOn q, retains L t → t = s
  | .cycle s => s ∈ treesOn q ∧ ¬ retains L s ∧ ∀ t ∈ treesOn q, t ≠ s → retains U t
  | .star => False

def region (p : J) (r : ℝ) (S : X → X → J → ℝ) :=
  admissible (call (required p r) S) (call (possible p r) S)

end SequenceQuartets
