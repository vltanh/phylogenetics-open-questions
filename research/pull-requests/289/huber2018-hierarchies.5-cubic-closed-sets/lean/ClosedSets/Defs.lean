import Mathlib

/-!
Finite, literal triplet definitions. Ordered records are allowed; exchanging the
first two entries of a resolved record or permuting a star makes no difference to
closedness. The table implementation uses one canonical record for each shape.
No graph algorithm correctness or complexity is assumed by these definitions.
-/
namespace ClosedSets

inductive Triplet (α : Type*) where
  | resolved (a b c : α)
  | star (a b c : α)
  deriving DecidableEq, Repr

variable {α : Type*} [DecidableEq α]

def support : Triplet α → Finset α
  | .resolved a b c => {a, b, c}
  | .star a b c => {a, b, c}

def distinct : Triplet α → Prop
  | .resolved a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c
  | .star a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- A resolved ab|c forbids ac or bc crossing the boundary; a star forbids all
three possible two-inside/one-outside patterns. -/
def compatible (A : Finset α) : Triplet α → Prop
  | .resolved a b c =>
      (a ∈ A → c ∈ A → b ∈ A) ∧ (b ∈ A → c ∈ A → a ∈ A)
  | .star a b c =>
      (a ∈ A → c ∈ A → b ∈ A) ∧ (b ∈ A → c ∈ A → a ∈ A) ∧
      (a ∈ A → b ∈ A → c ∈ A)

def Closed (R : Finset (Triplet α)) (A : Finset α) : Prop :=
  ∀ t ∈ R, compatible A t

def SN (U : Finset α) (R : Finset (Triplet α)) (A : Finset α) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ Closed R A

def SNFamily (U : Finset α) (R : Finset (Triplet α)) : Set (Finset α) :=
  {A | SN U R A}

/-- Intersection of all closed supersets of a seed inside the finite universe. -/
def closure (U : Finset α) (R : Finset (Triplet α)) (S : Finset α) : Set α :=
  {x | x ∈ U ∧ ∀ A : Finset α, A ⊆ U → Closed R A → S ⊆ A → x ∈ A}

def Valid (U : Finset α) (R : Finset (Triplet α)) : Prop :=
  ∀ t ∈ R, distinct t ∧ support t ⊆ U

def Dense (U : Finset α) (R : Finset (Triplet α)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
    ∃ t ∈ R, support t = {a, b, c}

def Binary (R : Finset (Triplet α)) : Prop :=
  ∀ t ∈ R, ∃ a b c, t = Triplet.resolved a b c

def expandOne : Triplet α → Finset (Triplet α)
  | .resolved a b c => {.resolved a b c}
  | .star a b c => {.resolved a b c, .resolved a c b, .resolved b c a}

def expand (R : Finset (Triplet α)) : Finset (Triplet α) :=
  R.biUnion expandOne

def firstResolution : Triplet α → Triplet α
  | .resolved a b c => .resolved a b c
  | .star a b c => .resolved a b c

/-- A query reads the whole mask on one unordered taxon triple. -/
def AgreesOn (Q : Finset (Finset α)) (R S : Finset (Triplet α)) : Prop :=
  ∀ t : Triplet α, support t ∈ Q → (t ∈ R ↔ t ∈ S)

/-- A transcript certificate for deciding whether this prescribed A is closed.
Every exact deterministic algorithm's queried cells satisfy this condition. -/
def DeterminesClosed (U : Finset α) (R : Finset (Triplet α))
    (A : Finset α) (Q : Finset (Finset α)) : Prop :=
  ∀ S : Finset (Triplet α), Dense U S → Valid U S →
    AgreesOn Q R S → (Closed R A ↔ Closed S A)

/-- Crossing supports with two taxa in A and one in the disjoint block B. -/
def crossings (A B : Finset α) : Finset (Finset α) :=
  ((A.powersetCard 2).product B).image (fun pc => insert pc.2 pc.1)

def orderedTriples (U : Finset α) : Finset (α × (α × α)) :=
  (U.product (U.product U)).filter
    (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)

/-- Choose the A-pair if exactly two of the triple's taxa lie in A. -/
def chooseCompatible (A : Finset α) (a b c : α) : Triplet α :=
  if a ∈ A ∧ b ∈ A then .resolved a b c
  else if a ∈ A ∧ c ∈ A then .resolved a c b
  else .resolved b c a

def baseline (U A : Finset α) : Finset (Triplet α) :=
  (orderedTriples U).image (fun q => chooseCompatible A q.1 q.2.1 q.2.2)

end ClosedSets
