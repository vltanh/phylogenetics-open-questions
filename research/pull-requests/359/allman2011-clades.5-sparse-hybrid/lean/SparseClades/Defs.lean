import Mathlib

/-! Literal finite clade systems and the sparse hybrid estimator.
Biological MSC identities are not definitions: they occur as explicit hypotheses
of the deterministic transfer theorem, and are credited to Allman et al. (2011).
-/
namespace SparseClades

open Finset

variable {α : Type*} [DecidableEq α]

def Compatible (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Laminar (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

/-- A rooted hierarchy recorded by its nontrivial clades. Multifurcations are allowed. -/
structure CladeTree (U : Finset α) where
  clades : Finset (Finset α)
  nontrivial : ∀ A ∈ clades, A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card
  compatible : Laminar clades

def universeClades (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter (fun A => 2 ≤ A.card ∧ A.card < U.card)

def Admissible (U A C : Finset α) (a b : α) : Prop :=
  A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card ∧
  C ⊆ U \ A ∧ C.Nonempty ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b

def coefficient (A C : Finset α) (a b : α) (D : Finset α) : ℝ :=
  if D \ A = C then
    (if a ∈ D then 1 else 0) - (if b ∈ D then 1 else 0)
  else 0

def invariant (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ S, p D * coefficient A C a b D

def bucket (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a : α) : ℝ :=
  ∑ D ∈ S, if D \ A = C ∧ a ∈ D then p D else 0

def outsideBuckets (S : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  (S.image (fun D => D \ A)).erase ∅

def Pass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C a b, Admissible U A C a b → |invariant S p A C a b| ≤ τ

def SparsePass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C ∈ outsideBuckets S A, ∀ a b,
    Admissible U A C a b → |bucket S p A C a - bucket S p A C b| ≤ τ

def empirical {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (trees : ι → Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ i, w i * (if D ∈ trees i then 1 else 0)

def treeScore (H : Finset (Finset α)) (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ H, coefficient A C a b D

noncomputable def candidates (S : Finset (Finset α)) (q : Finset α → ℝ) :=
  S.filter (fun A => 0 < q A)

noncomputable def anchors (K : Finset (Finset α)) (q : Finset α → ℝ) (τ : ℝ) :=
  K.filter (fun A => (1 : ℝ) / 3 + τ < q A)

noncomputable def lowAccepted (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) := by
  classical
  exact K.filter (fun A => A ∉ anchors K q τ ∧ Pass U S q A τ ∧
    ∀ B ∈ anchors K q τ, Compatible A B)

noncomputable def preliminary (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  anchors K q τ ∪ lowAccepted U S K q τ

noncomputable def conflictFilter (R : Finset (Finset α)) := by
  classical
  exact R.filter (fun A => ∀ B ∈ R, Compatible A B)

noncomputable def hybrid (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  conflictFilter (preliminary U S (candidates S q) q τ)

def l1Error (S : Finset (Finset α)) (p q : Finset α → ℝ) : ℝ :=
  ∑ D ∈ S, |p D - q D|

/-- Number of bucket-coordinate additions, excluding set and dictionary operations. -/
def coordinateUpdates (K : Finset (Finset α)) : ℕ :=
  ∑ A ∈ K, ∑ D ∈ K, (D ∩ A).card

def weightedMean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

noncomputable def badMass {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact ∑ ω, if ∃ j, τ < |err ω j| then w ω else 0

end SparseClades
