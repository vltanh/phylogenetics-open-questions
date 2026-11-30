module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace EQSCherry

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A record a b | c d. Orientations and duplicate records are harmless. -/
structure Quartet (α : Type*) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

def Quartet.Distinct (q : Quartet α) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧
  q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

def Quartet.In (q : Quartet α) (U : Finset α) : Prop :=
  q.a ∈ U ∧ q.b ∈ U ∧ q.c ∈ U ∧ q.d ∈ U

def Quartet.map (f : α → β) (q : Quartet α) : Quartet β :=
  ⟨f q.a, f q.b, f q.c, f q.d⟩

def Separated (q : Quartet α) (x y : α) : Prop :=
  ((x = q.a ∨ x = q.b) ∧ (y = q.c ∨ y = q.d)) ∨
  ((y = q.a ∨ y = q.b) ∧ (x = q.c ∨ x = q.d))

instance (q : Quartet α) : Decidable q.Distinct := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
instance (q : Quartet α) (x y : α) : Decidable (Separated q x y) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def ZeroGood (Q : List (Quartet α)) (x y : α) : Prop :=
  ∀ q ∈ Q, ¬Separated q x y

def goodCount (Q : List (Quartet α)) (x y : α) : ℕ :=
  (Q.filter (fun q => decide (Separated q x y))).length

/-- The exact, usual side representation of a binary unrooted phylogenetic tree.
Every edge contributes both nonempty proper sides. The last condition expresses
trivalence: a nonsingleton side splits into two disjoint sides. -/
structure BinarySystem (U : Finset α) (S : Finset (Finset α)) : Prop where
  bounded : ∀ A ∈ S, A ⊆ U
  nonempty : ∀ A ∈ S, A.Nonempty
  complement : ∀ A ∈ S, U \ A ∈ S
  compatible : ∀ A ∈ S, ∀ B ∈ S,
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = U
  binary : ∀ A ∈ S, 2 ≤ A.card →
    ∃ B ∈ S, ∃ C ∈ S, Disjoint B C ∧ B ∪ C = A
  singleton : ∀ x ∈ U, {x} ∈ S

/-- The three branch-leaf sets at an internal vertex; using a set forgets port order. -/
structure Tripod (U : Finset α) (S V : Finset (Finset α)) : Prop where
  sides : ∀ A ∈ V, A ∈ S
  three : V.card = 3
  disjoint : ∀ A ∈ V, ∀ B ∈ V, A ≠ B → Disjoint A B
  cover : V.biUnion id = U

/-- a,b lie in the two off-path branches and c,d in the third branch. -/
def At (V : Finset (Finset α)) (a b c d : α) : Prop :=
  ∃ A ∈ V, ∃ B ∈ V, ∃ C ∈ V,
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ C

def Witness (V W : Finset (Finset α)) (q : Quartet α) : Prop :=
  At V q.a q.b q.c q.d ∧ At W q.c q.d q.a q.b

def Connects (V W : Finset (Finset α)) (q : Quartet α) : Prop :=
  Witness V W q ∨ Witness W V q

def Displayed (U : Finset α) (S : Finset (Finset α)) (q : Quartet α) : Prop :=
  q.Distinct ∧ q.In U ∧ ∃ A ∈ S, q.a ∈ A ∧ q.b ∈ A ∧ q.c ∉ A ∧ q.d ∉ A

/-- All records are displayed, and every internal-vertex path has a record. -/
structure PathCover (U : Finset α) (S : Finset (Finset α)) (Q : List (Quartet α)) : Prop where
  displayed : ∀ q ∈ Q, Displayed U S q
  paths : ∀ V, Tripod U S V → ∀ W, Tripod U S W → V ≠ W →
    ∃ q ∈ Q, Connects V W q

def Cherry (S : Finset (Finset α)) (x y : α) : Prop :=
  x ≠ y ∧ {x,y} ∈ S

def pull (U : Finset α) (f : α → β) (B : Finset β) : Finset α :=
  U.filter fun x => f x ∈ B

def quotientSides (U : Finset α) (f : α → β) (S : Finset (Finset α)) :
    Finset (Finset β) :=
  (U.image f).powerset.filter fun B => pull U f B ∈ S

def SideFibers (U : Finset α) (f : α → β) (S : Finset (Finset α)) : Prop :=
  ∀ y ∈ U.image f, pull U f {y} ∈ S

def quotientRecords (f : α → β) (Q : List (Quartet α)) : List (Quartet β) :=
  (Q.map (Quartet.map f)).filter fun q => decide q.Distinct

def collapse (x y : α) (z : α) : α := if z = y then x else z

def trivialSides (U : Finset α) : Finset (Finset α) :=
  (U.image fun x => ({x} : Finset α)) ∪ (U.image fun x => U \ {x})

def expandSides (U : Finset α) (x y : α) (R : Finset (Finset α)) :
    Finset (Finset α) :=
  (R.image (pull U (collapse x y))) ∪ {{x},{y},U \ {x},U \ {y}}

/-- This reduction relation contains no target tree or correctness hypothesis.
At each step any observed zero-good pair may be selected. Its output is the
split family obtained by expanding the recorded cherries from the three-leaf base. -/
inductive Decodes : Finset α → List (Quartet α) → Finset (Finset α) → Prop
  | stop (U Q) (h : U.card = 3) : Decodes U Q (trivialSides U)
  | step {U Q R x y} (large : 4 ≤ U.card) (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
      (zero : ZeroGood Q x y)
      (tail : Decodes (U.erase y) (quotientRecords (collapse x y) Q) R) :
      Decodes U Q (expandSides U x y R)

/-- QMC's records in one child: retain the child taxa, replace every outside
label by that child's artificial taxon, and keep four-distinct-label images.
The artificial label is assumed outside the retained set when interpreted as a
QMC child. The guarded right child uses `dummy = x`, `A = U \ {x,y}`. -/
def qmcSideRecords (A : Finset α) (dummy : α) (Q : List (Quartet α)) :
    List (Quartet α) :=
  quotientRecords (fun z => if z ∈ A then z else dummy) Q

/-- The literal artificial-taxon map for the two-leaf child. `none` is its
fresh attachment taxon, while original labels are tagged by `some`. -/
def qmcPairLeftMap (x y z : α) : Option α :=
  if z = x ∨ z = y then some z else none

/-- Graft the three-leaf child `{x,y,attachment}` to the right child whose
attachment label is `x`. Both child side families are lifted to the original
taxa before taking their union, so the graft is expressed on actual splits. -/
def qmcPairGraft (U : Finset α) (x y : α) (R : Finset (Finset α)) :
    Finset (Finset α) :=
  ((trivialSides ({some x, some y, none} : Finset (Option α))).image
    (pull U (qmcPairLeftMap x y))) ∪
  (R.image (pull U (collapse x y)))

/-- The guarded QMC recursion with the two-leaf child eliminated only after its
literal three-leaf graft has been formed. At an unguarded node we allow ANY
fallback output and any positive number of cut-oracle calls. This overapproximates
all ordinary QMC cut oracles; the target tree is not in the definition. -/
inductive GuardedQMC :
    Finset α → List (Quartet α) → Finset (Finset α) → ℕ → Prop
  | stop (U Q) (h : U.card = 3) : GuardedQMC U Q (trivialSides U) 0
  | guard {U Q R x y calls} (large : 4 ≤ U.card) (hx : x ∈ U) (hy : y ∈ U)
      (ne : x ≠ y) (zero : ZeroGood Q x y)
      (right : GuardedQMC (U.erase y) (qmcSideRecords (U \ {x,y}) x Q) R calls) :
      GuardedQMC U Q (qmcPairGraft U x y R) calls
  | fallback {U Q R} (large : 4 ≤ U.card)
      (unguarded : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ZeroGood Q x y)
      (furtherCalls : ℕ) : GuardedQMC U Q R (furtherCalls + 1)

def crossPairs (q : Quartet α) : Finset (Finset α) :=
  {{q.a,q.c},{q.a,q.d},{q.b,q.c},{q.b,q.d}}

def allCross : List (Quartet α) → Finset (Finset α)
  | [] => ∅
  | q :: qs => crossPairs q ∪ allCross qs

def cherryPairs (U : Finset α) (S : Finset (Finset α)) : Finset (Finset α) :=
  U.powersetCard 2 ∩ S

/-! Weighted observations retain record identifiers under quotients. Weights are
nonnegative real numbers in the theorems; exact rational implementations are a
special case. `I` is the active record set and repeated quartet values are allowed. -/
variable {ι : Type*} [DecidableEq ι]

noncomputable def weightedMass (I : Finset ι) (w : ι → ℝ) (P : ι → Prop) : ℝ := by
  classical
  exact ∑ i ∈ I, if P i then w i else 0

noncomputable def weightedGood (I : Finset ι) (w : ι → ℝ)
    (q : ι → Quartet α) (x y : α) : ℝ :=
  weightedMass I w (fun i => Separated (q i) x y)

/-- A wrong quartet resolution across a vertex: the branches occupied by one
quartet leaf each are placed on opposite sides, while the other two taxa share
the third branch. The branches themselves need not be singleton sets. -/
def BadAt (V : Finset (Finset α)) (q : Quartet α) : Prop :=
  At V q.a q.c q.b q.d ∨ At V q.a q.d q.b q.c ∨
  At V q.b q.c q.a q.d ∨ At V q.b q.d q.a q.c

def WeightedValid (U : Finset α) (I : Finset ι) (q : ι → Quartet α) : Prop :=
  ∀ i ∈ I, (q i).Distinct ∧ (q i).In U

noncomputable def WeightedCover (U : Finset α) (S : Finset (Finset α))
    (I : Finset ι) (w : ι → ℝ) (q : ι → Quartet α) (coverage : ℝ) : Prop :=
  ∀ V, Tripod U S V → ∀ W, Tripod U S W → V ≠ W →
    coverage ≤ weightedMass I w (fun i => Connects V W (q i))

/-- A geometric margin on the observed records: correct path-witness mass and
local vertex pollution. No reconstruction or minimum-selection claim is assumed. -/
structure WeightedMargin (U : Finset α) (S : Finset (Finset α))
    (I : Finset ι) (w : ι → ℝ) (q : ι → Quartet α)
    (coverage pollution : ℝ) : Prop where
  nonnegative : ∀ i ∈ I, 0 ≤ w i
  valid : WeightedValid U I q
  paths : WeightedCover U S I w q coverage
  noise : ∀ V, Tripod U S V → weightedMass I w (fun i => BadAt V (q i)) ≤ pollution

def weightedLive (I : Finset ι) (f : α → β) (q : ι → Quartet α) : Finset ι :=
  I.filter fun i => ((q i).map f).Distinct

noncomputable def MinimumGood (U : Finset α) (I : Finset ι) (w : ι → ℝ)
    (q : ι → Quartet α) (x y : α) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → weightedGood I w q x y ≤ weightedGood I w q a b

/-- The observed minimum-support contraction relation. It has no target tree,
clean-record labels, coverage parameter or pollution parameter in its definition. -/
inductive WeightedDecodes (w : ι → ℝ) :
    Finset α → Finset ι → (ι → Quartet α) → Finset (Finset α) → Prop
  | stop (U I q) (h : U.card = 3) : WeightedDecodes w U I q (trivialSides U)
  | step {U I q R x y} (large : 4 ≤ U.card) (hx : x ∈ U) (hy : y ∈ U)
      (ne : x ≠ y) (minimum : MinimumGood U I w q x y)
      (tail : WeightedDecodes w (U.erase y) (weightedLive I (collapse x y) q)
        (fun i => (q i).map (collapse x y)) R) :
      WeightedDecodes w U I q (expandSides U x y R)

/-- The two conflicting quartet observations at the strict-margin boundary. -/
def fourTaxonRecords (i : Fin 2) : Quartet (Fin 4) :=
  if i=0 then ⟨0,1,2,3⟩ else ⟨0,2,1,3⟩

def fourTaxonSides : Finset (Finset (Fin 4)) :=
  trivialSides Finset.univ ∪ {{0,1},{2,3}}

def fourTaxonVertexLeft : Finset (Finset (Fin 4)) := {{0},{1},{2,3}}
def fourTaxonVertexRight : Finset (Finset (Fin 4)) := {{2},{3},{0,1}}

end EQSCherry
-- END SHARED DEFINITIONS
