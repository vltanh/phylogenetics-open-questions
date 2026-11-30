import Mathlib

/-! Canonical theorem-free definitions for the strict-supernetwork counterexample.
    The orientation of a split is immaterial; `SameSplit` identifies its two orders.
    This file and the Challenge are proof-free apart from decidability instances.
-/
namespace StrictSupernetwork

abbrev Split (α : Type*) := Finset α × Finset α

def flip {α : Type*} (p : Split α) : Split α := (p.2, p.1)

def SameSplit {α : Type*} (p q : Split α) : Prop := p = q ∨ p = flip q

section FiniteSets
variable {α : Type*} [DecidableEq α]

def support (p : Split α) : Finset α := p.1 ∪ p.2

def ValidSplit (p : Split α) : Prop :=
  p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2

def FullOn (U : Finset α) (p : Split α) : Prop := support p = U

def Compatible (p q : Split α) : Prop :=
  Disjoint p.1 q.1 ∨ Disjoint p.1 q.2 ∨
  Disjoint p.2 q.1 ∨ Disjoint p.2 q.2

def restrict (p : Split α) (U : Finset α) : Split α := (p.1 ∩ U, p.2 ∩ U)

def RawZ (p q : Split α) : Prop :=
  (p.1 ∩ q.1).Nonempty ∧ Disjoint p.1 q.2 ∧
  (p.2 ∩ q.1).Nonempty ∧ (p.2 ∩ q.2).Nonempty

def zFirst (p q : Split α) : Split α := (p.1, p.2 ∪ q.2)
def zSecond (p q : Split α) : Split α := (p.1 ∪ q.1, q.2)

def pendantSplits (U : Finset α) : Finset (Split α) :=
  U.image (fun x => ({x}, U.erase x))

structure InputTree (α : Type*) [DecidableEq α] where
  taxa : Finset α
  splits : Finset (Split α)
  deriving DecidableEq

def Occurs (T : InputTree α) (p : Split α) : Prop :=
  ∃ q ∈ T.splits, SameSplit p q

def Relevant (T : InputTree α) (p : Split α) : Prop :=
  (p.1 ∩ T.taxa).Nonempty ∧ (p.2 ∩ T.taxa).Nonempty

def Supported (T : InputTree α) (p : Split α) : Prop :=
  Relevant T p → Occurs T (restrict p T.taxa)

def Unanimous (profile : List (InputTree α)) (p : Split α) : Prop :=
  ∀ T ∈ profile, Supported T p

/-- A split encoding of an unrooted tree. Buneman's classical equivalence supplies
    the graph interpretation; for `quartet` below the graph is explicit. -/
def TreeEncoding (T : InputTree α) : Prop :=
  (∀ p ∈ T.splits, ValidSplit p ∧ FullOn T.taxa p) ∧
  (∀ p ∈ T.splits, ∀ q ∈ T.splits, Compatible p q) ∧
  (∀ x ∈ T.taxa, Occurs T ({x}, T.taxa.erase x))

/-- The five edge splits of the quartet `ab|cd`, including all pendant edges. -/
def quartet (a b c d : α) : InputTree α :=
  let U : Finset α := {a, b, c, d}
  ⟨U, insert ({a, b}, {c, d}) (pendantSplits U)⟩

/-- Set-union of all input edge splits. The witness list below chooses an
    orientation of each distinct unordered split exactly once. -/
def InitialEncoding (profile : List (InputTree α)) (state : List (Split α)) : Prop :=
  (∀ p ∈ state, ∃ T ∈ profile, Occurs T p) ∧
  (∀ T ∈ profile, ∀ p ∈ T.splits, ∃ q ∈ state, SameSplit p q)

structure Move (α : Type*) where
  i : ℕ
  j : ℕ
  p : Split α
  q : Split α
  out1 : Split α
  out2 : Split α

def LegalMove (state : List (Split α)) (m : Move α) : Prop :=
  m.i < state.length ∧ m.j < state.length ∧ m.i ≠ m.j ∧
  SameSplit (state.getD m.i (∅, ∅)) m.p ∧
  SameSplit (state.getD m.j (∅, ∅)) m.q ∧
  ValidSplit m.p ∧ ValidSplit m.q ∧ ValidSplit m.out1 ∧ ValidSplit m.out2 ∧
  RawZ m.p m.q ∧
  SameSplit m.out1 (zFirst m.p m.q) ∧
  SameSplit m.out2 (zSecond m.p m.q) ∧
  (¬ SameSplit m.out1 m.p ∨ ¬ SameSplit m.out2 m.q)

def applyMove (state : List (Split α)) (m : Move α) : List (Split α) :=
  (state.set m.i m.out1).set m.j m.out2

def runTrace (state : List (Split α)) : List (Move α) → List (Split α)
  | [] => state
  | m :: ms => runTrace (applyMove state m) ms

def ValidTrace (state : List (Split α)) : List (Move α) → Prop
  | [] => True
  | m :: ms => LegalMove state m ∧ ValidTrace (applyMove state m) ms

instance legalMoveDecidable (state : List (Split α)) (m : Move α) :
    Decidable (LegalMove state m) := by
  unfold LegalMove SameSplit RawZ ValidSplit zFirst zSecond flip
  infer_instance

instance validTraceDecidable (state : List (Split α)) (moves : List (Move α)) :
    Decidable (ValidTrace state moves) := by
  induction moves generalizing state with
  | nil => exact isTrue trivial
  | cons m ms ih =>
      change Decidable (LegalMove state m ∧ ValidTrace (applyMove state m) ms)
      letI := ih (applyMove state m)
      infer_instance

/-- Four-cell detection: an incompatible full pair is witnessed together in
    at least one sampled taxon set. This is the four-way partition property
    expressed in split coordinates. -/
def FourCellCoverage (U : Finset α) (profile : List (InputTree α)) : Prop :=
  ∀ p q : Split α, ValidSplit p → FullOn U p → ValidSplit q → FullOn U q →
    ¬ Compatible p q →
    ∃ T ∈ profile, ¬ Compatible (restrict p T.taxa) (restrict q T.taxa)

/-- Oriented split occurrences in each input tree are pairwise compatible. -/
def CompatibleOccurrences (T : InputTree α) : Prop :=
  ∀ p q : Split α, Occurs T p → Occurs T q → Compatible p q

def OutputOccurs (U : Finset α) (state : List (Split α)) (p : Split α) : Prop :=
  (∃ q ∈ state, FullOn U q ∧ SameSplit p q) ∨
  ∃ q ∈ pendantSplits U, SameSplit p q

def StrictOccurs (U : Finset α) (profile : List (InputTree α))
    (state : List (Split α)) (p : Split α) : Prop :=
  OutputOccurs U state p ∧ Unanimous profile p

def NoSingletonDomain (T : InputTree α) : Prop :=
  ∀ x ∈ T.taxa, ∃ y ∈ T.taxa, y ≠ x

instance sameSplitDecidable (p q : Split α) : Decidable (SameSplit p q) := by
  unfold SameSplit; infer_instance
instance fullOnDecidable (U : Finset α) (p : Split α) : Decidable (FullOn U p) := by
  unfold FullOn; infer_instance
instance validSplitDecidable (p : Split α) : Decidable (ValidSplit p) := by
  unfold ValidSplit; infer_instance
instance compatibleDecidable (p q : Split α) : Decidable (Compatible p q) := by
  unfold Compatible; infer_instance
instance rawZDecidable (p q : Split α) : Decidable (RawZ p q) := by
  unfold RawZ; infer_instance
instance occursDecidable (T : InputTree α) (p : Split α) : Decidable (Occurs T p) := by
  unfold Occurs; infer_instance
instance relevantDecidable (T : InputTree α) (p : Split α) : Decidable (Relevant T p) := by
  unfold Relevant; infer_instance
instance supportedDecidable (T : InputTree α) (p : Split α) : Decidable (Supported T p) := by
  unfold Supported; infer_instance
instance unanimousDecidable (P : List (InputTree α)) (p : Split α) : Decidable (Unanimous P p) := by
  unfold Unanimous; infer_instance
instance treeEncodingDecidable (T : InputTree α) : Decidable (TreeEncoding T) := by
  unfold TreeEncoding; infer_instance
instance initialEncodingDecidable (P : List (InputTree α)) (s : List (Split α)) :
    Decidable (InitialEncoding P s) := by
  unfold InitialEncoding; infer_instance
instance noSingletonDecidable (T : InputTree α) : Decidable (NoSingletonDomain T) := by
  unfold NoSingletonDomain; infer_instance
instance outputOccursDecidable (U : Finset α) (s : List (Split α)) (p : Split α) :
    Decidable (OutputOccurs U s p) := by
  unfold OutputOccurs; infer_instance
instance strictOccursDecidable (U : Finset α) (P : List (InputTree α))
    (s : List (Split α)) (p : Split α) : Decidable (StrictOccurs U P s p) := by
  unfold StrictOccurs; infer_instance

section Inflation
variable {β : Type*} [DecidableEq β] [Fintype α]

/-- Preimages replace each source taxon by a block of target taxa. -/
def liftSet (f : α → β) (A : Finset β) : Finset α :=
  Finset.univ.filter (fun x => f x ∈ A)

def liftSplit (f : α → β) (p : Split β) : Split α :=
  (liftSet f p.1, liftSet f p.2)

/-- Substitute a star of new leaves for each old leaf. Internal block edges are
    the lifted old pendant edges; the union adds the new pendant edges. -/
def inflateTree (f : α → β) (T : InputTree β) : InputTree α :=
  ⟨liftSet f T.taxa,
    T.splits.image (liftSplit f) ∪ pendantSplits (liftSet f T.taxa)⟩

end Inflation

end FiniteSets

abbrev Taxon := Fin 5

def fromIndices (xs : List ℕ) : Finset Taxon :=
  xs.foldr (fun n acc => insert ⟨n % 5, Nat.mod_lt _ (by decide)⟩ acc) ∅

def splitOf (xs ys : List ℕ) : Split Taxon := (fromIndices xs, fromIndices ys)

def universe : Finset Taxon := Finset.univ

def profile : List (InputTree Taxon) :=
  [quartet 0 3 1 2, quartet 0 2 1 3, quartet 0 1 2 4, quartet 0 1 3 4]

def firstTarget : Split Taxon := splitOf [0, 1, 3] [2, 4]
def secondTarget : Split Taxon := splitOf [0, 1, 2] [3, 4]

def initial : List (Split Taxon) :=
  [splitOf [0,1,2] [3], splitOf [0,1,2] [4],
   splitOf [0,1,3] [2], splitOf [0,1,3] [4],
   splitOf [0,1,4] [2], splitOf [0,1,4] [3],
   splitOf [0,1] [2,4], splitOf [0,1] [3,4],
   splitOf [0,2,3] [1], splitOf [0,2,4] [1],
   splitOf [0,2] [1,3], splitOf [0,3,4] [1],
   splitOf [0,3] [1,2], splitOf [0] [1,2,3],
   splitOf [0] [1,2,4], splitOf [0] [1,3,4]]

def witnessTrace : List (Move Taxon) :=
  [⟨12, 6, splitOf [0,3] [1,2], splitOf [0,1] [2,4], splitOf [0,3] [1,2,4], splitOf [0,1,3] [2,4]⟩,
   ⟨10, 7, splitOf [0,2] [1,3], splitOf [0,1] [3,4], splitOf [0,2] [1,3,4], splitOf [0,1,2] [3,4]⟩,
   ⟨0, 6, splitOf [3] [0,1,2], splitOf [0,1,3] [2,4], splitOf [0,1,2,4] [3], splitOf [0,1,3] [2,4]⟩,
   ⟨1, 6, splitOf [4] [0,1,2], splitOf [2,4] [0,1,3], splitOf [0,1,2,3] [4], splitOf [0,1,3] [2,4]⟩,
   ⟨2, 7, splitOf [2] [0,1,3], splitOf [0,1,2] [3,4], splitOf [0,1,3,4] [2], splitOf [0,1,2] [3,4]⟩,
   ⟨3, 7, splitOf [4] [0,1,3], splitOf [3,4] [0,1,2], splitOf [0,1,2,3] [4], splitOf [0,1,2] [3,4]⟩,
   ⟨4, 6, splitOf [2] [0,1,4], splitOf [2,4] [0,1,3], splitOf [0,1,3,4] [2], splitOf [0,1,3] [2,4]⟩,
   ⟨5, 6, splitOf [3] [0,1,4], splitOf [0,1,3] [2,4], splitOf [0,1,2,4] [3], splitOf [0,1,3] [2,4]⟩,
   ⟨6, 8, splitOf [2,4] [0,1,3], splitOf [0,2,3] [1], splitOf [0,1,3] [2,4], splitOf [0,2,3,4] [1]⟩,
   ⟨6, 11, splitOf [2,4] [0,1,3], splitOf [0,3,4] [1], splitOf [0,1,3] [2,4], splitOf [0,2,3,4] [1]⟩,
   ⟨6, 13, splitOf [2,4] [0,1,3], splitOf [1,2,3] [0], splitOf [0,1,3] [2,4], splitOf [0] [1,2,3,4]⟩,
   ⟨6, 15, splitOf [2,4] [0,1,3], splitOf [1,3,4] [0], splitOf [0,1,3] [2,4], splitOf [0] [1,2,3,4]⟩,
   ⟨7, 9, splitOf [3,4] [0,1,2], splitOf [0,2,4] [1], splitOf [0,1,2] [3,4], splitOf [0,2,3,4] [1]⟩,
   ⟨7, 14, splitOf [3,4] [0,1,2], splitOf [1,2,4] [0], splitOf [0,1,2] [3,4], splitOf [0] [1,2,3,4]⟩]

def terminal : List (Split Taxon) :=
  [splitOf [0,1,2,4] [3],
   splitOf [0,1,2,3] [4],
   splitOf [0,1,3,4] [2],
   splitOf [0,1,2,3] [4],
   splitOf [0,1,3,4] [2],
   splitOf [0,1,2,4] [3],
   splitOf [0,1,3] [2,4],
   splitOf [0,1,2] [3,4],
   splitOf [0,2,3,4] [1],
   splitOf [0,2,3,4] [1],
   splitOf [0,2] [1,3,4],
   splitOf [0,2,3,4] [1],
   splitOf [0,3] [1,2,4],
   splitOf [0] [1,2,3,4],
   splitOf [0] [1,2,3,4],
   splitOf [0] [1,2,3,4]]

def strictSeven : List (Split Taxon) :=
  [splitOf [0,1,2,3] [4], splitOf [0,1,2,4] [3],
   splitOf [0,1,2] [3,4], splitOf [0,1,3,4] [2],
   splitOf [0,1,3] [2,4], splitOf [0,2,3,4] [1],
   splitOf [0] [1,2,3,4]]

end StrictSupernetwork
