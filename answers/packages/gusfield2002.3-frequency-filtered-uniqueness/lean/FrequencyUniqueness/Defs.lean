import Mathlib

/-! A manually audited proof draft. Lean's kernel and Comparator were not run. -/

namespace FrequencyUniqueness

open Finset

-- BEGIN SHARED DEFINITIONS

abbrev Copy (n : ℕ) := Fin n × Bool
abbrev Matrix (n m : ℕ) := Copy n → Fin m → Bool

/-- The classical binary four-gamete characterization of perfect phylogeny. -/
def Compatible {X C : Type*} (H : X → C → Bool) : Prop :=
  ∀ c d, ∃ a b : Bool, ∀ x, ¬(H x c = a ∧ H x d = b)

/-- Allele dosage: 0 and 2 are homozygous; 1 is heterozygous. -/
def dosage (a b : Bool) : ℕ := a.toNat + b.toNat

def SameGenotypes {n m : ℕ} (H K : Matrix n m) : Prop :=
  ∀ i c, dosage (H (i, false) c) (H (i, true) c) =
    dosage (K (i, false) c) (K (i, true) c)

/-- Homologue order is unobservable, independently for each individual. -/
def SamePhase {n m : ℕ} (H K : Matrix n m) : Prop :=
  ∀ i, ((K (i, false) = H (i, false)) ∧ (K (i, true) = H (i, true))) ∨
    ((K (i, false) = H (i, true)) ∧ (K (i, true) = H (i, false)))

def UniquePhase {n m : ℕ} (H : Matrix n m) : Prop :=
  ∀ K, Compatible K → SameGenotypes H K → SamePhase H K

def BothHomozygotes {n m : ℕ} (H : Matrix n m) : Prop :=
  ∀ c b, ∃ i, H (i, false) c = b ∧ H (i, true) c = b

def shore {X C : Type*} [Fintype X] (H : X → C → Bool) (c : C) (b : Bool) : Finset X :=
  Finset.univ.filter (fun x => H x c = b)

def shores {X C : Type*} [Fintype X] [Fintype C] [DecidableEq X]
    (H : X → C → Bool) : Finset (Finset X) :=
  Finset.univ.image (fun cb : C × Bool => shore H cb.1 cb.2)

def IsMinimalShore {X : Type*} (F : Finset (Finset X)) (A : Finset X) : Prop :=
  A ∈ F ∧ ∀ B ∈ F, B ⊆ A → A ⊆ B

noncomputable def minimalShoreFamily {X : Type*} (F : Finset (Finset X)) : Finset (Finset X) :=
  by classical exact F.filter (fun A => IsMinimalShore F A)

def SplitCompatible {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F,
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = Finset.univ

def ComplementClosed {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) : Prop := ∀ A ∈ F, Aᶜ ∈ F

def Balanced {X C : Type*} [Fintype X] (H : X → C → Bool) (s : ℕ) : Prop :=
  ∀ c b, s ≤ (shore H c b).card

/-- An internal matching edge in a set of chromosome positions. -/
def Hit {n : ℕ} (A : Finset (Copy n)) : Prop :=
  ∃ i, (i, false) ∈ A ∧ (i, true) ∈ A

def moved {X : Type*} [DecidableEq X] (A : Finset X) (σ : Equiv.Perm X) : Finset X :=
  A.map σ.toEmbedding

/-- Uniformly permute the labelled copies, then pair the two positions of each individual. -/
def permuted {n m : ℕ} (H : Matrix n m) (σ : Equiv.Perm (Copy n)) : Matrix n m :=
  fun x c => H (σ.symm x) c

noncomputable def badShore {n : ℕ} (A : Finset (Copy n)) : Finset (Equiv.Perm (Copy n)) :=
  by classical exact Finset.univ.filter (fun σ => ¬Hit (moved A σ))

noncomputable def badPhase {n m : ℕ} (H : Matrix n m) : Finset (Equiv.Perm (Copy n)) :=
  by classical exact Finset.univ.filter (fun σ => ¬UniquePhase (permuted H σ))

noncomputable def probability {X : Type*} [Fintype X] (E : Finset X) : ℚ :=
  (E.card : ℚ) / Fintype.card X

def noHitProbability (n a : ℕ) : ℚ :=
  ((2 ^ a * n.choose a : ℕ) : ℚ) / (2 * n).choose a

/-- Relocating a private mutation to another sampled chromosome. -/
def relocate {X C : Type*} [DecidableEq C] [DecidableEq X]
    (H : X → C → Bool) (c : C) (v : X) : X → C → Bool :=
  fun x d => if d = c then decide (x = v) else H x d

def PrivateAt {X C : Type*} (H : X → C → Bool) (c : C) (v : X) : Prop :=
  ∀ x, H x c = true ↔ x = v

-- END SHARED DEFINITIONS

end FrequencyUniqueness
