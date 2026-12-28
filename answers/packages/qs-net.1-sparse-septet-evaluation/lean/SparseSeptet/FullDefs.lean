module

public import SparseSeptet.Defs

@[expose] public section

set_option autoImplicit false

namespace SparseSeptet

abbrev SeptetTable (α : Type*) := Finset α → Finset α → ℚ

/-- Empty minima are assigned zero only to make the definitions total.
    Every minimum used in the certificate theorem has a nonempty index set. -/
def finiteMin (S : Finset ℚ) : ℚ :=
  if h : S.Nonempty then S.min' h else 0

def rightMinimum {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T E : Finset α) : ℚ :=
  finiteMin ((E.powersetCard 4).image (f T))

def extensionGap {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D : Finset α) (x : α) : ℚ :=
  f T D - rightMinimum f T (insert x D)

/-- These are precisely the four terms from one side in the source's 4|4
    formula, over all 4|4 restrictions of A|B. Repeated values are harmless. -/
def orientedGaps {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) : Finset ℚ :=
  (A.powersetCard 3).biUnion fun T =>
    (B.powersetCard 4).biUnion fun D =>
      (A \ T).image (extensionGap f T D)

def fullGaps {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) : Finset ℚ :=
  orientedGaps f A B ∪ orientedGaps f B A

/-- QS-Net equations (3)--(4), flattened into their elementary differences. -/
def balancedWeight {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) : ℚ :=
  finiteMin (fullGaps f A B)

def decodeSide {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U T D : Finset α) : Finset α :=
  T ∪ (U \ (T ∪ D)).filter
    (fun x => rightMinimum f T (insert x D) < f T D)

/-- Anchor r belongs to the triple; the other two triple taxa determine it. -/
def fullCertificates {α : Type*} [DecidableEq α]
    (U : Finset α) (r : α) : Finset (Finset α × Finset α) :=
  ((U.erase r).powersetCard 2).biUnion fun P =>
    ((U \ insert r P).powersetCard 4).image (fun D => (insert r P, D))

def positiveFullCertificates {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) : Finset (Finset α × Finset α) :=
  (fullCertificates U r).filter (fun c => 0 < f c.1 c.2)

def decodeProbeBudget (n p : ℕ) : ℕ := 5 * n * p

def verificationProbeBudget (n p : ℕ) : ℕ := 48 * (n.choose 4) ^ 2 * p

def positiveBalancedSides {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) : Finset (Finset α) :=
  U.powerset.filter fun A =>
    r ∈ A ∧ 4 ≤ A.card ∧ 4 ≤ (U \ A).card ∧
      0 < balancedWeight f A (U \ A)

end SparseSeptet
