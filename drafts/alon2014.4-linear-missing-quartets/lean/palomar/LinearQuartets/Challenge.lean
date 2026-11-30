module
public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace LinearQuartets
open Finset
set_option autoImplicit false

/-- Increasing order records each four-taxon set exactly once. -/
abbrev Cell (n : ℕ) := Fin 4 ↪o Fin n
abbrev Scope (k n : ℕ) := Fin k ↪o Fin n
abbrev System (n : ℕ) := Cell n → Fin 3
abbrev PartialSystem (n : ℕ) := Cell n → Option (Fin 3)
abbrev Word := Fin 5 → Fin 3

def taxa {k n : ℕ} (e : Scope k n) : Finset (Fin n) := univ.map e.toEmbedding
def cell5 (i : Fin 5) : Cell 5 := i.succAboveOrderEmb
def pull {k n : ℕ} (Q : System n) (e : Scope k n) : System k := fun c => Q (c.trans e)
def partialPull {k n : ℕ} (P : PartialSystem n) (e : Scope k n) : PartialSystem k := fun c => P (c.trans e)
def row {n : ℕ} (Q : System n) (e : Scope 5 n) : Word := fun i => Q ((cell5 i).trans e)

/-- The fifteen literal binary five-taxon profiles. Digit 0,1,2 identifies the
partner of the smallest taxon in its increasing four-taxon order. -/
def fiveRows : Fin 15 → Word :=
  ![![0,0,0,0,0],
    ![0,0,0,1,1],
    ![0,0,0,2,2],
    ![0,1,1,2,2],
    ![0,2,2,2,2],
    ![1,0,2,1,1],
    ![1,1,0,0,0],
    ![1,1,1,0,2],
    ![1,1,2,0,1],
    ![1,2,2,2,1],
    ![2,0,1,1,1],
    ![2,1,1,1,2],
    ![2,2,0,0,0],
    ![2,2,1,1,0],
    ![2,2,2,2,0]]

def TreeLike {n : ℕ} (Q : System n) : Prop :=
  ∀ e : Scope 5 n, ∃ r : Fin 15, row Q e = fiveRows r

def Extends {n : ℕ} (Q : System n) (P : PartialSystem n) : Prop :=
  ∀ c v, P c = some v → Q c = v

def ThreeCompatible {n : ℕ} (P : PartialSystem n) : Prop :=
  ∀ a b c x y z, P a = some x → P b = some y → P c = some z →
    ∃ Q : System n, TreeLike Q ∧ Q a = x ∧ Q b = y ∧ Q c = z

def LinearHoles {n : ℕ} (P : PartialSystem n) : Prop :=
  ∀ a b, P a = none → P b = none → a ≠ b → (taxa a ∩ taxa b).card ≤ 1

/-- A taxon outside every missing support meeting the chosen support twice.
This is a condition only on missing supports, not on their topology values. -/
def FreeWitness {n : ℕ} (P : PartialSystem n) (c : Cell n) (x : Fin n) : Prop :=
  x ∉ taxa c ∧ ∀ d : Cell n, P d = none → 2 ≤ (taxa c ∩ taxa d).card → x ∉ taxa d

/-- Every hole has a taxon absent from its overlap-at-least-two neighbourhood. -/
def WitnessHoles {n : ℕ} (P : PartialSystem n) : Prop :=
  ∀ c : Cell n, P c = none → ∃ x : Fin n, FreeWitness P c x

/-- All specified values in a five-scope are present except possibly one. -/
def CleanScope {n : ℕ} (P : PartialSystem n) (e : Scope 5 n) : Prop :=
  ∀ a b : Cell 5, partialPull P e a = none → partialPull P e b = none → a = b

/-- A full extension agreeing with every compatible clean five-scope. -/
def CleanFill {n : ℕ} (P : PartialSystem n) (Q : System n) : Prop :=
  Extends Q P ∧ ∀ e : Scope 5 n, CleanScope P e → ∀ W : System 5,
    TreeLike W → Extends W (partialPull P e) → pull Q e = W

/-- The actual algorithm only fills a hole from a clean five-scope. -/
def CleanForcedFill {n : ℕ} (P : PartialSystem n) (Q : System n) : Prop :=
  Extends Q P ∧ ∀ c, P c = none → ∃ e : Scope 5 n, ∃ d : Cell 5, ∃ W : System 5,
    CleanScope P e ∧ d.trans e = c ∧ TreeLike W ∧
    Extends W (partialPull P e) ∧ Q c = W d

def LocalThree {n : ℕ} (P : PartialSystem n) : Prop :=
  (∀ e : Scope 5 n, ThreeCompatible (partialPull P e)) ∧
  (∀ e : Scope 6 n, ThreeCompatible (partialPull P e))

def LocalExtension {k n : ℕ} (P : PartialSystem n) (e : Scope k n) : Prop :=
  ∃ Q : System k, TreeLike Q ∧ Extends Q (partialPull P e)

def supports6 : Fin 15 → Finset (Fin 6) :=
  ![{0,1,2,3},
    {0,1,2,4},
    {0,1,2,5},
    {0,1,3,4},
    {0,1,3,5},
    {0,1,4,5},
    {0,2,3,4},
    {0,2,3,5},
    {0,2,4,5},
    {0,3,4,5},
    {1,2,3,4},
    {1,2,3,5},
    {1,2,4,5},
    {1,3,4,5},
    {2,3,4,5}]

/-- The ten quartet supports on six taxa containing an anchor. -/
def anchorDomain (a : Fin 6) : Finset (Fin 15) :=
  univ.filter fun i => a ∈ supports6 i

def cell6 (i : Fin 15) : Cell 6 := (supports6 i).orderEmbOfFin (by fin_cases i <;> decide)

def sixRows : Fin 105 → Fin 15 → Fin 3 :=
  ![![0,0,2,0,2,2,0,2,2,2,0,2,2,2,2],
    ![0,0,2,0,2,2,2,2,2,2,2,2,2,2,0],
    ![0,0,2,0,2,2,1,2,2,2,1,2,2,2,1],
    ![2,2,2,0,2,2,0,2,2,2,0,0,0,2,2],
    ![1,0,2,2,2,2,1,2,2,2,1,1,2,0,1],
    ![0,1,2,1,2,2,2,2,2,2,2,2,1,1,0],
    ![0,2,2,2,2,2,2,2,2,2,2,2,0,0,0],
    ![2,2,2,2,2,2,2,2,2,2,0,0,0,0,0],
    ![1,2,2,2,2,2,2,2,2,2,1,1,0,0,0],
    ![2,0,2,1,2,2,1,2,2,2,1,0,2,1,1],
    ![2,2,2,1,2,2,1,2,2,2,0,0,0,1,1],
    ![2,1,2,1,2,2,1,2,2,2,2,0,1,1,1],
    ![1,1,2,0,2,2,0,2,2,2,0,1,1,2,2],
    ![1,1,2,2,2,2,0,2,2,2,1,1,1,0,2],
    ![1,1,2,1,2,2,0,2,2,2,2,1,1,1,2],
    ![0,0,0,0,0,0,0,2,2,2,0,2,2,2,2],
    ![0,0,0,0,0,0,2,2,2,2,2,2,2,2,0],
    ![0,0,0,0,0,0,1,2,2,2,1,2,2,2,1],
    ![1,1,1,0,2,2,0,0,0,2,0,1,1,2,2],
    ![1,1,1,2,2,2,0,0,0,2,1,1,1,0,2],
    ![1,1,1,1,2,2,0,0,0,2,2,1,1,1,2],
    ![2,0,2,1,1,2,1,1,2,0,1,0,2,1,1],
    ![2,2,2,1,1,2,1,1,2,0,0,0,0,1,1],
    ![2,1,2,1,1,2,1,1,2,0,2,0,1,1,1],
    ![0,2,2,2,2,1,2,2,1,1,2,2,0,0,0],
    ![2,2,2,2,2,1,2,2,1,1,0,0,0,0,0],
    ![1,2,2,2,2,1,2,2,1,1,1,1,0,0,0],
    ![2,2,2,0,0,0,0,0,0,2,0,0,0,2,2],
    ![0,0,0,0,0,0,0,0,0,2,0,0,0,2,2],
    ![1,1,1,0,0,0,0,0,0,2,0,0,0,2,2],
    ![1,0,0,2,2,0,1,1,2,0,1,1,2,0,1],
    ![0,0,0,0,0,0,1,1,2,0,1,1,2,0,1],
    ![2,0,0,1,1,0,1,1,2,0,1,1,2,0,1],
    ![0,1,0,1,0,2,2,2,1,1,2,2,1,1,0],
    ![0,0,0,0,0,0,2,2,1,1,2,2,1,1,0],
    ![0,2,0,2,0,1,2,2,1,1,2,2,1,1,0],
    ![0,1,1,1,1,2,2,2,0,0,2,2,1,1,0],
    ![1,1,1,1,1,2,0,0,0,0,2,2,1,1,0],
    ![2,1,1,1,1,2,1,1,0,0,2,2,1,1,0],
    ![1,0,1,2,2,1,1,0,2,1,1,1,2,0,1],
    ![1,1,1,2,2,1,0,0,0,1,1,1,2,0,1],
    ![1,2,1,2,2,1,2,0,1,1,1,1,2,0,1],
    ![2,2,2,0,1,1,0,1,1,2,0,0,0,2,2],
    ![2,2,2,1,1,1,1,1,1,0,0,0,0,2,2],
    ![2,2,2,2,1,1,2,1,1,1,0,0,0,2,2],
    ![0,2,2,2,2,0,2,2,0,0,2,2,0,0,0],
    ![2,2,2,2,2,0,2,2,0,0,0,0,0,0,0],
    ![1,2,2,2,2,0,2,2,0,0,1,1,0,0,0],
    ![0,0,0,0,0,0,2,2,0,0,2,2,0,0,0],
    ![1,1,1,2,2,0,0,0,0,0,1,1,0,0,0],
    ![2,2,2,1,1,0,1,1,0,0,0,0,0,0,0],
    ![2,2,2,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,0,2,2,0,1,1,0,0,1,1,0,0,0],
    ![0,0,0,0,0,0,1,1,0,0,1,1,0,0,0],
    ![2,0,0,1,1,0,1,1,0,0,1,1,0,0,0],
    ![0,1,1,1,1,0,2,2,0,0,2,2,0,0,0],
    ![1,1,1,1,1,0,0,0,0,0,2,2,0,0,0],
    ![2,1,1,1,1,0,1,1,0,0,2,2,0,0,0],
    ![2,0,2,1,0,2,1,0,2,1,1,0,2,1,1],
    ![2,2,2,1,0,2,1,0,2,1,0,0,0,1,1],
    ![2,1,2,1,0,2,1,0,2,1,2,0,1,1,1],
    ![0,0,0,0,0,0,1,0,2,1,1,0,2,1,1],
    ![1,1,1,1,0,2,0,0,0,1,2,0,1,1,1],
    ![2,2,2,2,0,1,2,0,1,1,0,0,0,1,1],
    ![2,2,2,0,0,0,0,0,0,1,0,0,0,1,1],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,1,1],
    ![1,1,1,0,0,0,0,0,0,1,0,0,0,1,1],
    ![0,1,0,1,0,2,2,0,1,1,2,0,1,1,1],
    ![0,0,0,0,0,0,2,0,1,1,2,0,1,1,1],
    ![0,2,0,2,0,1,2,0,1,1,2,0,1,1,1],
    ![1,0,1,2,0,1,1,0,2,1,1,0,2,1,1],
    ![1,1,1,2,0,1,0,0,0,1,1,0,2,1,1],
    ![1,2,1,2,0,1,2,0,1,1,1,0,2,1,1],
    ![1,1,0,0,2,2,0,1,1,2,0,1,1,2,2],
    ![1,1,0,2,2,2,0,1,1,2,1,1,1,0,2],
    ![1,1,0,1,2,2,0,1,1,2,2,1,1,1,2],
    ![0,0,0,0,0,0,0,1,1,2,0,1,1,2,2],
    ![2,1,0,1,1,2,1,1,1,0,2,1,1,1,2],
    ![1,2,0,2,2,1,2,1,1,1,1,1,1,0,2],
    ![1,0,0,2,2,0,1,1,1,0,1,1,1,0,2],
    ![0,0,0,0,0,0,1,1,1,0,1,1,1,0,2],
    ![2,0,0,1,1,0,1,1,1,0,1,1,1,0,2],
    ![0,1,0,1,0,2,2,1,1,1,2,1,1,1,2],
    ![0,0,0,0,0,0,2,1,1,1,2,1,1,1,2],
    ![0,2,0,2,0,1,2,1,1,1,2,1,1,1,2],
    ![2,2,0,0,1,1,0,1,1,2,0,1,1,2,2],
    ![2,2,0,1,1,1,1,1,1,0,0,1,1,2,2],
    ![2,2,0,2,1,1,2,1,1,1,0,1,1,2,2],
    ![0,0,1,0,1,1,0,2,2,2,0,2,2,2,2],
    ![0,0,1,0,1,1,2,2,2,2,2,2,2,2,0],
    ![0,0,1,0,1,1,1,2,2,2,1,2,2,2,1],
    ![1,1,1,0,1,1,0,0,0,2,0,2,2,2,2],
    ![2,0,1,1,1,1,1,1,2,0,1,2,2,2,1],
    ![0,2,1,2,1,1,2,2,1,1,2,2,2,2,0],
    ![0,1,1,1,1,1,2,2,0,0,2,2,2,2,0],
    ![1,1,1,1,1,1,0,0,0,0,2,2,2,2,0],
    ![2,1,1,1,1,1,1,1,0,0,2,2,2,2,0],
    ![1,0,1,2,1,1,1,0,2,1,1,2,2,2,1],
    ![1,1,1,2,1,1,0,0,0,1,1,2,2,2,1],
    ![1,2,1,2,1,1,2,0,1,1,1,2,2,2,1],
    ![2,2,1,0,1,1,0,1,1,2,0,2,2,2,2],
    ![2,2,1,1,1,1,1,1,1,0,0,2,2,2,2],
    ![2,2,1,2,1,1,2,1,1,1,0,2,2,2,2]]

/-- Quartet indices for the five-set omitting a, ordered by its omitted leaf. -/
def fiveIndices : Fin 6 → Fin 5 → Fin 15 :=
  ![![14,13,12,11,10],
    ![14,9,8,7,6],
    ![13,9,5,4,3],
    ![12,8,5,2,1],
    ![11,7,4,2,0],
    ![10,6,3,1,0]]

def fiveMasks : Finset (Finset (Fin 15)) :=
  (univ : Finset (Fin 6)).image fun a => (univ : Finset (Fin 5)).image (fiveIndices a)

def triples {k : ℕ} (D : Finset (Fin k)) : Finset (Finset (Fin k)) := D.powersetCard 3

def Fits {k m : ℕ} (R : Fin m → Fin k → Fin 3) (D : Finset (Fin k)) (q : Fin k → Fin 3) : Prop :=
  ∃ r : Fin m, ∀ i ∈ D, R r i = q i

def LocalFits {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (C : Finset (Finset (Fin k))) (q : Fin k → Fin 3) : Prop :=
  ∀ S ∈ C, Fits R S q

def cell6Code (c : Cell 6) : Fin 15 :=
  if taxa c = supports6 0 then 0 else
  if taxa c = supports6 1 then 1 else
  if taxa c = supports6 2 then 2 else
  if taxa c = supports6 3 then 3 else
  if taxa c = supports6 4 then 4 else
  if taxa c = supports6 5 then 5 else
  if taxa c = supports6 6 then 6 else
  if taxa c = supports6 7 then 7 else
  if taxa c = supports6 8 then 8 else
  if taxa c = supports6 9 then 9 else
  if taxa c = supports6 10 then 10 else
  if taxa c = supports6 11 then 11 else
  if taxa c = supports6 12 then 12 else
  if taxa c = supports6 13 then 13 else 14


def counterDomain : Finset (Fin 15) := univ \ {0,5}
def counterValues : Fin 15 → Fin 3 := ![0,0,0,0,1,0,0,1,1,2,0,1,1,2,2]

def counterPartial : PartialSystem 6 := fun c =>
  if cell6Code c ∈ counterDomain then some (counterValues (cell6Code c)) else none

def ForcedFill {n : ℕ} (P : PartialSystem n) (Q : System n) : Prop :=
  Extends Q P ∧ ∀ c, P c = none → ∃ e : Scope 5 n, ∃ d : Cell 5, ∃ W : System 5,
    d.trans e = c ∧ TreeLike W ∧ Extends W (partialPull P e) ∧ Q c = W d

/-- A case tree. Rejection uses one explicit local constraint; a leaf supplies
an actual profile row. This is ordinary kernel reduction, not native_decide. -/
inductive Certificate (k m : ℕ) where
  | leaf (r : Fin m)
  | bad (S : Finset (Fin k))
  | split (i : Fin k) (zero one two : Certificate k m)

def contextMatches {k : ℕ} (q : Fin k → Fin 3) (p : Fin k → Option (Fin 3)) : Prop :=
  ∀ i v, p i = some v → q i = v

def compatibleContext {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (S : Finset (Fin k)) (p : Fin k → Option (Fin 3)) : Prop :=
  ∃ r : Fin m, ∀ i ∈ S, p i = none ∨ p i = some (R r i)

def checkCertificate {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (C : Finset (Finset (Fin k)))
    (p : Fin k → Option (Fin 3)) : Certificate k m → Bool
  | .leaf r => decide (∀ i ∈ D, p i = some (R r i))
  | .bad S => decide (S ∈ C ∧ ¬ compatibleContext R S p)
  | .split i z o t =>
      checkCertificate R D C (Function.update p i (some 0)) z &&
      checkCertificate R D C (Function.update p i (some 1)) o &&
      checkCertificate R D C (Function.update p i (some 2)) t

abbrev TaggedTaxon := Fin 4 × ℕ

def affineCoordinate (i j : ℕ) (t : Fin 4) : ℕ := ![i,j,i+j,i+2*j] t
def affineHole (i j : ℕ) : Finset TaggedTaxon := univ.image fun t => (t,affineCoordinate i j t)
def tagBlock (t : Fin 4) (k : ℕ) : Finset TaggedTaxon := (range k).image fun x => (t,x)
def affineGround (m : ℕ) : Finset TaggedTaxon :=
  ((tagBlock 0 m ∪ tagBlock 1 m) ∪ tagBlock 2 (2*m)) ∪ tagBlock 3 (3*m)
def affineHoles (m : ℕ) : Finset (Finset TaggedTaxon) :=
  ((range m) ×ˢ (range m)).image fun p => affineHole p.1 p.2

/-- A witness-pattern example with nonlinear holes and no global anchor. -/
def doubleBlockHoles : Finset (Finset (Fin 10)) :=
  {{0,1,2,3},{0,1,2,4},{5,6,7,8},{5,6,7,9}}

def doubleBlockPartial : PartialSystem 10 :=
  fun c => if taxa c ∈ doubleBlockHoles then none else some 0

end LinearQuartets
-- END SHARED DEFINITIONS

namespace LinearQuartetsChallenge
open LinearQuartets
open Finset
set_option autoImplicit false

theorem certificate_sound {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (C : Finset (Finset (Fin k)))
    (q : Fin k → Fin 3) (hlocal : LocalFits R C q)
    (cert : Certificate k m) (p : Fin k → Option (Fin 3))
    (hp : contextMatches q p) (hc : checkCertificate R D C p cert = true) :
    Fits R D q := by
  sorry

theorem local_five_exists (P : PartialSystem 5) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b) :
    ∃ Q : System 5, TreeLike Q ∧ Extends Q P := by
  sorry

theorem local_five_unique (P : PartialSystem 5)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (Q R : System 5) (hQ : TreeLike Q) (hR : TreeLike R)
    (heQ : Extends Q P) (heR : Extends R P) : Q = R := by
  sorry

theorem local_six_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (hm : ∃ a, P a = none) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  sorry

theorem holes_unique_in_scope {k n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (e : Scope k n) (hk : k ≤ 6) (a b : Cell n)
    (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e)
    (hpa : P a = none) (hpb : P b = none) : a = b := by
  sorry

theorem five_patches_coherent {n : ℕ} (hn : 6 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P)
    (a b : Scope 5 n) (A B : System 5)
    (hA : TreeLike A ∧ Extends A (partialPull P a))
    (hB : TreeLike B ∧ Extends B (partialPull P b))
    (ca cb : Cell 5) (he : ca.trans a = cb.trans b) : A ca = B cb := by
  sorry

theorem linear_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  sorry

theorem linear_completion_iff_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  sorry

theorem forced_fill_correct {n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (Q : System n) (hf : ForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  sorry

theorem no_local_extension {k n : ℕ} (P : PartialSystem n) (e : Scope k n)
    (h : ¬ LocalExtension P e) : ¬ ∃ Q : System n, TreeLike Q ∧ Extends Q P := by
  sorry

theorem overlap_two_counterexample :
    ThreeCompatible counterPartial ∧
    (¬ ∃ Q : System 6, TreeLike Q ∧ Extends Q counterPartial) ∧
    (∀ c, counterPartial c = none ↔ c = cell6 0 ∨ c = cell6 5) ∧
    (taxa (cell6 0) ∩ taxa (cell6 5)).card = 2 := by
  sorry

theorem quadratic_linear_design (m : ℕ) :
    (affineGround m).card = 7*m ∧ (affineHoles m).card = m*m ∧
    (∀ H ∈ affineHoles m, H.card = 4 ∧ H ⊆ affineGround m) ∧
    (∀ A ∈ affineHoles m, ∀ B ∈ affineHoles m, A ≠ B → (A ∩ B).card ≤ 1) := by
  sorry

theorem local_six_anchor_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (a : Fin 6) (ha : ∀ c, P c = none → a ∉ taxa c) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  sorry

theorem witness_chart_coherent {n : ℕ} (P : PartialSystem n) (hl : LocalThree P)
    (c : Cell n) (hp : P c = none) (x : Fin n) (hw : FreeWitness P c x)
    (e : Scope 5 n) (he : taxa e = insert x (taxa c))
    (f : Scope 5 n) (hf : CleanScope P f) (hcf : taxa c ⊆ taxa f)
    (A B : System 5) (hA : TreeLike A ∧ Extends A (partialPull P e))
    (hB : TreeLike B ∧ Extends B (partialPull P f))
    (ca cb : Cell 5) (hca : ca.trans e = c) (hcb : cb.trans f = c) :
    A ca = B cb := by
  sorry

theorem witness_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  sorry

theorem witness_completion_iff_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  sorry

theorem clean_forced_fill_correct {n : ℕ} (P : PartialSystem n) (Q : System n)
    (hf : CleanForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  sorry

theorem linear_implies_witness {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) : WitnessHoles P := by
  sorry

theorem common_anchor_implies_witness {n : ℕ} (P : PartialSystem n)
    (x : Fin n) (hx : ∀ c, P c = none → x ∉ taxa c) : WitnessHoles P := by
  sorry

theorem witness_class_strict :
    WitnessHoles doubleBlockPartial ∧ ¬ LinearHoles doubleBlockPartial ∧
    (∀ x : Fin 10, ∃ c : Cell 10, doubleBlockPartial c = none ∧ x ∈ taxa c) := by
  sorry

end LinearQuartetsChallenge
