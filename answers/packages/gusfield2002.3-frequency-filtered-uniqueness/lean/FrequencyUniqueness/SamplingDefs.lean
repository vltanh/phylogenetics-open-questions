module

public import FrequencyUniqueness.Defs

@[expose] public section
noncomputable section
namespace FrequencyUniqueness

open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

abbrev Clade (n : ℕ) := Finset (Copy n)
abbrev Lengths (n : ℕ) := Clade n → ℝ
abbrev Sites (n m : ℕ) := Fin m → Clade n

variable {n : ℕ}

/-- With a known zero ancestor, the one-shores must be laminar. -/
def RootCompatible {X C : Type*} (H : X → C → Bool) : Prop :=
  ∀ c d, (∀ x, ¬(H x c = true ∧ H x d = true)) ∨
    (∀ x, H x c = true → H x d = true) ∨ (∀ x, H x d = true → H x c = true)

def RootUnique {m : ℕ} (H : Matrix n m) : Prop :=
  ∀ K, RootCompatible K → SameGenotypes H K → SamePhase H K

def badRoot {m : ℕ} (H : Matrix n m) : Finset (Equiv.Perm (Copy n)) :=
  univ.filter (fun σ => ¬RootUnique (permuted H σ))

def treeLength (t : Lengths n) : ℝ := ∑ A, t A

/-- A rooted tree represented by the descendant sets of edges with positive lengths. -/
structure RootedLengths (t : Lengths n) : Prop where
  nonneg : ∀ A, 0 ≤ t A
  positive : 0 < treeLength t
  proper : ∀ A, 0 < t A → A.Nonempty ∧ A ≠ univ
  nested : ∀ A B, 0 < t A → 0 < t B → Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def separates (x y : Copy n) (A : Clade n) : Prop := x ∈ A ∧ y ∉ A

/-- Length from x to its common ancestor with y, measured on the x side. -/
def delay (t : Lengths n) (x y : Copy n) : ℝ := ∑ A, if separates x y A then t A else 0

def hap {m : ℕ} (w : Sites n m) : Matrix n m := fun x j => decide (x ∈ w j)

def draw (t : Lengths n) (A : Clade n) : ℝ := t A / treeLength t

def weight {m : ℕ} (t : Lengths n) (w : Sites n m) : ℝ := ∏ j, draw t (w j)

/-- The probability of unique phase for independent mutations in consecutive blocks. -/
def success (t : Lengths n) (a b : ℕ) : ℝ :=
  ∑ u : Sites n a, weight t u * ∑ v : Sites n b,
    if RootUnique (hap (Fin.append u v)) then weight t v else 0

def good (t : Lengths n) (δ : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => δ / (2*n) ≤ t {(i,false)} ∧ δ ≤ delay t (i,false) (i,true))

def short (u δ : ℝ) : ℝ := if u < δ then 1 else 0

def penalty (t : Lengths n) (δ : ℝ) (i : Fin n) : ℝ :=
  short (t {(i,false)}) (δ/(2*n)) + short (delay t (i,false) (i,true)) δ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean tree length and two-lineage times of the rate-one Kingman coalescent. -/
structure KingmanMarginals (μ : Measure Ω) (T : Ω → Lengths n) : Prop where
  tree : ∀ ω, RootedLengths (T ω)
  measurable : ∀ A, Measurable (fun ω => T ω A)
  finite : Integrable (fun ω => treeLength (T ω)) μ
  total : (∫ ω, treeLength (T ω) ∂μ) = 2 * (harmonic (2*n-1) : ℝ)
  pair : ∀ x y : Copy n, x ≠ y → ∀ u : ℝ, 0 < u →
    (∫ ω, short (delay (T ω) x y) u ∂μ) = 1 - Real.exp (-u)

def uniqueness (μ : Measure Ω) (T : Ω → Lengths n) (a b : ℕ) : ℝ :=
  ∫ ω, success (T ω) a b ∂μ

def mass (t : Lengths n) (P : Clade n → Prop) : ℝ :=
  ∑ A, if P A then t A else 0

def miss (t : Lengths n) (P : Clade n → Prop) (m : ℕ) : ℝ :=
  ∑ w : Sites n m, if ∀ j, ¬P (w j) then weight t w else 0

def marked (t : Lengths n) (δ : ℝ) (A : Clade n) : Prop :=
  ∃ i ∈ good t δ, A = {(i,false)}

end FrequencyUniqueness
