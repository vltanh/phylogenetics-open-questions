module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace DegreeFive

variable {α : Type*} [DecidableEq α]

/-- The rooted weak-hierarchy property. All three twofold-only intersections
cannot be nonempty. This is weaker than weak compatibility of the splits. -/
def WeakHierarchy (C : Finset (Finset α)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C,
    (A ∩ B) \ D = ∅ ∨ (A ∩ D) \ B = ∅ ∨ (B ∩ D) \ A = ∅

/-- A split with side `A` separates the first taxon pair from the second. -/
def SplitDisplays (A : Finset α) (a b c d : α) : Prop :=
  (a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨
  (c ∈ A ∧ d ∈ A ∧ a ∉ A ∧ b ∉ A)

/-- The three resolutions of one four-taxon support are all split-displayed. -/
def AllThreeQuartets (C : Finset (Finset α)) (a b c d : α) : Prop :=
  (∃ A ∈ C, SplitDisplays A a b c d) ∧
  (∃ B ∈ C, SplitDisplays B a c b d) ∧
  (∃ D ∈ C, SplitDisplays D a d b c)

/-- The standard four-taxon characterization of weak split compatibility. -/
def WeaklyCompatible (C : Finset (Finset α)) : Prop :=
  ∀ a b c d : α, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ AllThreeQuartets C a b c d

/-- Closure in the input clusters, with an explicit finite ambient set. -/
noncomputable def hull (U : Finset α) (C : Finset (Finset α))
    (A : Finset α) : Finset α := by
  classical
  exact U.filter (fun x => ∀ D ∈ C, A ⊆ D → x ∈ D)

/-- Both nonempty sides of a residual split are actual input clusters. -/
def ResidualSide (C : Finset (Finset α)) (R A : Finset α) : Prop :=
  A ∈ C ∧ A.Nonempty ∧ A ⊂ R ∧ R \ A ∈ C

/-- One side per residual split, oriented to avoid a specified taxon. -/
noncomputable def residualSides (C : Finset (Finset α)) (R : Finset α)
    (a : α) : Finset (Finset α) := by
  classical
  exact C.filter (fun A => ResidualSide C R A ∧ a ∉ A)

noncomputable def residualEntries (C : Finset (Finset α)) (R : Finset α) :
    Finset (Finset α) :=
  if h : R.Nonempty then residualSides C R (Classical.choose h) else ∅

def side (R A : Finset α) (b : Bool) : Finset α :=
  if b then A else R \ A

abbrev Cube := Bool × Bool × Bool

def code (A B D : Finset α) (x : α) : Cube :=
  (decide (x ∈ A), decide (x ∈ B), decide (x ∈ D))

def CubeWeak (P : Finset Cube) : Prop :=
  ∀ a b c : Bool,
    ¬ ((a, b, !c) ∈ P ∧ (a, !b, c) ∈ P ∧ (!a, b, c) ∈ P)

def CubeCross (P : Finset Cube) : Prop :=
  ∀ a b : Bool, ∃ c : Bool, (a, b, c) ∈ P

def gate (i : Fin 6) (a b : Bool) : Bool :=
  match i.val with
  | 0 => false
  | 1 => true
  | 2 => a
  | 3 => !a
  | 4 => b
  | _ => !b

def Cross (R A B : Finset α) : Prop :=
  ∀ a b : Bool, (side R A a ∩ side R B b).Nonempty

/-- A literal cluster partition, with unordered and distinct child clusters. -/
def Partition (C : Finset (Finset α)) (P : Finset (Finset α))
    (V : Finset α) : Prop :=
  P ⊆ C ∧ (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  P.biUnion id = V

/-- The four taxon coordinates determine a parent and two children. -/
abbrev Signature (α : Type*) := (α × α) × (α × α)

noncomputable def parent (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.1.1, s.2.1}

noncomputable def child₁ (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.1.1, s.1.2}

noncomputable def child₂ (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.2.1, s.2.2}

def signatures (U : Finset α) : Finset (Signature α) :=
  (U ×ˢ U) ×ˢ (U ×ˢ U)

noncomputable def residual (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) (E : Finset (Finset α)) : Finset α :=
  parent U C s \ (child₁ U C s ∪ child₂ U C s ∪ E.biUnion id)

/-- One residual list entry produces a candidate complete partition. -/
noncomputable def assemble (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) (E : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  insert (child₁ U C s) (insert (child₂ U C s)
    (insert A (insert (residual U C s E \ A) E)))

noncomputable def candidates (U : Finset α) (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) :=
  (signatures U).biUnion (fun s =>
    (C.powersetCard (r - 4)).biUnion (fun E =>
      (residualEntries C (residual U C s E)).image (assemble U C s E)))

noncomputable def decompositions (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact (C.powersetCard r).filter (fun P =>
    Partition C P (P.biUnion id) ∧ P.biUnion id ∈ C)

noncomputable def enumerated (U : Finset α) (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact (candidates U C r).filter (fun P =>
    P.card = r ∧ Partition C P (P.biUnion id) ∧ P.biUnion id ∈ C)

def degreeFiveBudget (n k : ℕ) : ℕ :=
  n ^ 4 * k + n * k ^ 2 + n ^ 2 * (n ^ 3 + n ^ 4 + 2 * n ^ 5)

def nonCircularExample : Finset (Finset (Fin 5)) :=
  {{1}, {2}, {3}, {4}, {1,2,3,4}, {1,2}, {1,3}, {1,4}}

end DegreeFive
-- END SHARED DEFINITIONS
