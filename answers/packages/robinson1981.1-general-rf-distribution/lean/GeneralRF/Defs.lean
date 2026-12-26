module

public import Mathlib

/-! Canonical split-system definitions and the weighted-core algorithm.

One taxon is distinguished and omitted from `U`. A split is represented by its
nonempty side contained in `U`; compatibility is laminarity. This representation
allows missing trivial splits, hence taxa at internal vertices and multiple taxa
at one vertex. No correctness field or graph-counting oracle is assumed.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace GeneralRF

open scoped BigOperators symmDiff
open Finset Polynomial

abbrev Poly := Polynomial ℤ
abbrev Table := Polynomial Poly

def Laminar {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Compatible {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Laminar A B

def clusterUniverse {α : Type*} [DecidableEq α] (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter (fun A => A.Nonempty)

def trivialSplits {α : Type*} [DecidableEq α] (U : Finset α) : Finset (Finset α) :=
  insert U (U.image fun x => {x})

noncomputable def allFamilies {α : Type*} [DecidableEq α]
    (U : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact (clusterUniverse U).powerset.filter Compatible

noncomputable def coreFamilies {α : Type*} [DecidableEq α]
    (U : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact (clusterUniverse U).powerset.filter
    (fun F => Compatible F ∧ Disjoint F (trivialSplits U))

def splitDistance {α : Type*} [DecidableEq α] (A B : Finset α) : ℕ :=
  (A ∆ B).card

noncomputable def distancePolynomial {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (A : Finset α) : Poly :=
  ∑ B ∈ F, X ^ splitDistance A B

def extendFamily {α : Type*} [DecidableEq α]
    (D : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F ×ˢ D.powerset).image (fun p => p.1 ∪ p.2)

/-- A rooted weighted tree: `join A B` joins their roots by one new edge,
retaining A's root. Every rooted finite weighted tree has such a presentation. -/
inductive Core where
  | vertex : ℕ → Core
  | join : Core → Core → Core
  deriving DecidableEq

def Core.mass : Core → ℕ
  | .vertex w => w
  | .join A B => A.mass + B.mass

def Core.edges : Core → ℕ
  | .vertex _ => 0
  | .join A B => A.edges + B.edges + 1

def Core.Positive : Core → Prop
  | .vertex w => 0 < w
  | .join A B => A.Positive ∧ B.Positive

/-- Independent choices for every edge: true retains its reference split. -/
def Choices : Core → Type
  | .vertex _ => Unit
  | .join A B => Bool × Choices A × Choices B

noncomputable instance choicesFintype (T : Core) : Fintype (Choices T) := by
  induction T with
  | vertex w => exact inferInstanceAs (Fintype Unit)
  | join A B hA hB =>
    letI := hA
    letI := hB
    exact inferInstanceAs (Fintype (Bool × Choices A × Choices B))

def openWeight : (T : Core) → Choices T → ℕ
  | .vertex w, _ => w
  | .join A B, (cut, a, b) =>
    if cut then openWeight A a else openWeight A a + openWeight B b

/-- `q w` is the local refinement polynomial for a component of degree w+2. -/
noncomputable def cutTerm (q : ℕ → Poly) : (T : Core) → Choices T → Poly
  | .vertex _, _ => 1
  | .join A B, (cut, a, b) =>
    if cut then (1 - X ^ 2) * cutTerm q A a * cutTerm q B b * q (openWeight B b)
    else X * cutTerm q A a * cutTerm q B b

noncomputable def cutTable (q : ℕ → Poly) (T : Core) : Table :=
  ∑ c : Choices T, monomial (openWeight T c) (cutTerm q T c)

noncomputable def closeTable (q : ℕ → Poly) (P : Table) : Poly :=
  P.sum (fun w a => a * q w)

noncomputable def joinTables (q : ℕ → Poly) (P Q : Table) : Table :=
  C (X : Poly) * (P * Q) + C ((1 - (X : Poly) ^ 2) * closeTable q Q) * P

noncomputable def dynamicTable (q : ℕ → Poly) : Core → Table
  | .vertex w => monomial w 1
  | .join A B => joinTables q (dynamicTable q A) (dynamicTable q B)

noncomputable def dynamicPolynomial (q : ℕ → Poly) (T : Core) : Poly :=
  closeTable q (dynamicTable q T)

noncomputable def cutPolynomial (q : ℕ → Poly) (T : Core) : Poly :=
  ∑ c : Choices T, cutTerm q T c * q (openWeight T c)

/-- Classical leaf-insertion counts, indexed by d-2 and internal edge count.
The zero weight is a harmless out-of-domain value; phylogenetic weights are positive. -/
def starCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, j => if j = 0 then 1 else 0
  | w + 2, 0 => starCount (w + 1) 0
  | w + 2, j + 1 =>
    (j + 2) * starCount (w + 1) (j + 1) + (w + j + 3) * starCount (w + 1) j

noncomputable def starPolynomial (w : ℕ) : Poly :=
  ∑ j ∈ range w, monomial j (starCount w j : ℤ)

noncomputable def fullDynamicPolynomial (n : ℕ) (T : Core) : Poly :=
  (1 + X) ^ n * dynamicPolynomial starPolynomial T

end GeneralRF
-- END SHARED DEFINITIONS
