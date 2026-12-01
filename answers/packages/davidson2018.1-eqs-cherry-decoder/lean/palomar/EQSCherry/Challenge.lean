module

public import Mathlib

/-! Independent statements for exact reconstruction by zero-good cherry contraction.
Only Mathlib is imported. The exact finite side-family, quartet-display, tripod,
quotient and observed-reduction definitions are copied from the proof library.
The intentional holes below are the Palomar challenge targets, not proof claims.
The EQS special case is path coverage by the original authors' definition. -/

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

namespace EQSCherryChallenge

open EQSCherry Finset
open scoped BigOperators
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem goodCount_zero (Q : List (Quartet α)) (x y : α) :
    goodCount Q x y = 0 ↔ ZeroGood Q x y := by
  sorry

theorem leaf_tripod {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) {x : α} (hx : x ∈ U) :
    ∃ V, Tripod U S V ∧ {x} ∈ V := by
  sorry

theorem common_tripod_cherry {U : Finset α} {S V : Finset (Finset α)}
    (hS : BinarySystem U S) (hV : Tripod U S V) {x y : α}
    (ne : x ≠ y) (hx : {x} ∈ V) (hy : {y} ∈ V) : Cherry S x y := by
  sorry

theorem witness_separates {U : Finset α} {S V W : Finset (Finset α)}
    (hV : Tripod U S V) (hW : Tripod U S W) {q : Quartet α} {x y : α}
    (hx : {x} ∈ V) (hy : {y} ∈ W) (h : Connects V W q) : Separated q x y := by
  sorry

theorem displayed_not_separated {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {q : Quartet α} (hq : Displayed U S q)
    {x y : α} (hxy : Cherry S x y) : ¬Separated q x y := by
  sorry

theorem zeroGood_iff_cherry {U : Finset α} {S : Finset (Finset α)} {Q : List (Quartet α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) (hQ : PathCover U S Q)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    ZeroGood Q x y ↔ Cherry S x y := by
  sorry

theorem cherry_exists {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, Cherry S x y := by
  sorry

theorem quotient_system {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S) :
    BinarySystem (U.image f) (quotientSides U f S) := by
  sorry

theorem quotient_displayed {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {q : Quartet α} (hq : Displayed U S q) (hd : (q.map f).Distinct) :
    Displayed (U.image f) (quotientSides U f S) (q.map f) := by
  sorry

theorem lift_tripod {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {V : Finset (Finset β)}
    (hv : Tripod (U.image f) (quotientSides U f S) V) :
    Tripod U S (V.image (pull U f)) := by
  sorry

theorem quotient_pathCover {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {Q : List (Quartet α)} (hQ : PathCover U S Q) :
    PathCover (U.image f) (quotientSides U f S) (quotientRecords f Q) := by
  sorry

theorem expand_quotient {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (ch : Cherry S x y) :
    expandSides U x y (quotientSides U (collapse x y) S) = S := by
  sorry

theorem three_taxon_sides {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : U.card=3) : S=trivialSides U := by
  sorry

theorem decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : Decodes U Q R) : R=S := by
  sorry

theorem decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : ∃ R, Decodes U Q R := by
  sorry

theorem reconstruct_pathCover {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : Decodes U Q S ∧ ∀ R, Decodes U Q R → R=S := by
  sorry

theorem zero_certificate_pair_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)}
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card.choose 2 ≤ 4*Q.length + (cherryPairs U S).card := by
  sorry

theorem cherry_count_bound {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) :
    2*(cherryPairs U S).card ≤ U.card := by
  sorry

theorem pathCover_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) :
    U.card.choose 2 ≤ 4*Q.length+(cherryPairs U S).card ∧
      2*(cherryPairs U S).card ≤ U.card := by
  sorry

theorem quadratic_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card*(U.card-2) ≤ 8*Q.length := by
  sorry

theorem pathCover_quadratic_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) : U.card*(U.card-2) ≤ 8*Q.length := by
  sorry

theorem doubling_charge_bound (s : ℕ → ℕ) (r n : ℕ)
    (start : 1 ≤ s 0) (step : ∀ i < r, 2*s i ≤ s (i+1))
    (finish : s r ≤ n) : 2^r ≤ n := by
  sorry

theorem amortized_move_bound (m n moves : ℕ) (hn : 0<n)
    (charges : Fin (4*m) → ℕ) (paid : moves ≤ ∑ i,charges i)
    (powers : ∀ i,2^(charges i) ≤ n) : moves ≤ 4*m*Nat.log2 n := by
  sorry

theorem weightedCover_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (cover : WeightedCover U S I w q coverage) :
    WeightedCover (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage := by
  sorry

theorem weightedPollution_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    (hw : ∀ i ∈ I, 0 ≤ w i) (valid : WeightedValid U I q)
    {V : Finset (Finset β)} (hV : Tripod (U.image f) (quotientSides U f S) V) :
    weightedMass (weightedLive I f q) w (fun i => BadAt V ((q i).map f)) ≤
      weightedMass I w (fun i => BadAt (V.image (pull U f)) (q i)) := by
  sorry

theorem weightedMargin_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    {coverage pollution : ℝ} (h : WeightedMargin U S I w q coverage pollution) :
    WeightedMargin (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage pollution := by
  sorry

theorem weightedGood_cherry_le {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ch : Cherry S x y) :
    weightedGood I w q x y ≤ pollution := by
  sorry

theorem weightedGood_noncherry_ge {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (notch : ¬Cherry S x y) :
    coverage ≤ weightedGood I w q x y := by
  sorry

theorem minimumGood_cherry {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (minimum : MinimumGood U I w q x y) : Cherry S x y := by
  sorry

theorem weighted_decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    (gap : pollution < coverage) (run : WeightedDecodes w U I q R) : R=S := by
  sorry

theorem weighted_decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    ∃ R, WeightedDecodes w U I q R := by
  sorry

theorem weighted_reconstruct {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  sorry

theorem contamination_margin {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution) :
    WeightedMargin U S I w q coverage pollution := by
  sorry

theorem weighted_reconstruct_contaminated {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution)
    (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  sorry

theorem weightedCover_delete {U : Finset α} {S : Finset (Finset α)}
    {P C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted : ℝ}
    (hw : ∀ i ∈ P, 0 ≤ w i) (sub : C ⊆ P)
    (cover : WeightedCover U S P w q coverage)
    (budget : weightedMass (P \ C) w (fun _ => True) ≤ deleted) :
    WeightedCover U S C w q (coverage-deleted) := by
  sorry

theorem weighted_reconstruct_corrupted {U : Finset α} {S : Finset (Finset α)}
    {P I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted inserted : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hwP : ∀ i ∈ P, 0 ≤ w i) (hwI : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (subP : C ⊆ P) (subI : C ⊆ I)
    (clean : ∀ i ∈ P, Displayed U S (q i))
    (cover : WeightedCover U S P w q coverage)
    (deletions : weightedMass (P \ C) w (fun _ => True) ≤ deleted)
    (insertions : weightedMass (I \ C) w (fun _ => True) ≤ inserted)
    (gap : deleted+inserted < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  sorry

theorem fourTaxon_binary : BinarySystem (univ : Finset (Fin 4)) fourTaxonSides := by
  sorry

theorem fourTaxon_equal_margin (t : ℝ) :
    WeightedMargin (univ : Finset (Fin 4)) fourTaxonSides (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords t t ↔ 0 ≤ t := by
  sorry

theorem fourTaxon_false_minimum (t : ℝ) (ht : 0 ≤ t) :
    MinimumGood (univ : Finset (Fin 4)) (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords 0 2 ∧ ¬Cherry fourTaxonSides 0 2 ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 1 = t ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 2 = t := by
  sorry

theorem fourTaxon_wrong_run (t : ℝ) (ht : 0 ≤ t) :
    ∃ R, WeightedDecodes (fun _ : Fin 2 => t) (univ : Finset (Fin 4))
      (univ : Finset (Fin 2)) fourTaxonRecords R ∧ R ≠ fourTaxonSides := by
  sorry

theorem qmc_pair_projection {U : Finset α} {x y : α} {Q : List (Quartet α)}
    (valid : ∀ q ∈ Q, q.In U) :
    qmcSideRecords (U \ {x,y}) x Q = quotientRecords (collapse x y) Q := by
  sorry

theorem qmc_pair_left_empty (x y : α) (Q : List (Quartet α)) :
    quotientRecords (qmcPairLeftMap x y) Q = [] := by
  sorry

theorem qmc_pair_graft {U : Finset α} {x y : α} {R : Finset (Finset α)}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (hR : BinarySystem (U.erase y) R) :
    qmcPairGraft U x y R = expandSides U x y R := by
  sorry

theorem guarded_qmc_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} {calls : ℕ}
    (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : GuardedQMC U Q R calls) : R = S ∧ calls = 0 := by
  sorry

theorem guarded_qmc_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : GuardedQMC U Q S 0 := by
  sorry

end EQSCherryChallenge
