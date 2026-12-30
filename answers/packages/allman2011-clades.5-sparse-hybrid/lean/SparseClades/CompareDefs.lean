module

public import SparseClades.Defs

@[expose] public section
noncomputable section
namespace SparseCladesChallenge
open Finset Filter Topology MeasureTheory

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)
abbrev Table (α : Type*) := Finset α → ℝ

/-- Each rejected clade conflicts with an accepted clade of at least its frequency. -/
structure Greedy (S : Family α) (q : Table α) (G : Family α) : Prop where
  sub : G ⊆ S
  tree : Laminar G
  blocked : ∀ A ∈ S, A ∉ G → ∃ B ∈ G, ¬Compatible A B ∧ q A ≤ q B

/-- Process a list in its given order, keeping compatible clades. -/
def scan : List (Finset α) → Family α → Family α
  | [], G => G
  | A :: t, G => by
      classical
      exact scan t (if ∀ B ∈ G, Compatible A B then insert A G else G)

def Anomaly (S H : Family α) (p : Table α) (r : ℝ) : Prop :=
  ∃ A ∈ S, A ∉ H ∧ ∀ B ∈ H, ¬Compatible A B → p B + 2*r < p A

def Protected (S H : Family α) (p : Table α) (r : ℝ) : Prop :=
  ∀ A ∈ S, A ∉ H → ∃ B ∈ H, ¬Compatible A B ∧ p A + 2*r < p B

/-- Population conditions with slack r. -/
structure Signal (U : Finset α) (S H : Family α) (p : Table α) (r : ℝ) : Prop where
  sub : H ⊆ S
  tree : Laminar H
  positive : ∀ A ∈ H, r < p A
  safe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ)/3
  zero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S p A C a b = 0
  gap : ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧ 2*r < |invariant S p A C a b|

def Side (S H : Family α) (p : Table α) (z : Bool) (r : ℝ) : Prop :=
  if z then Anomaly S H p r else Protected S H p r

def Regular (U : Finset α) (S H : Family α) (p : Table α) : Prop :=
  Signal U S H p 0 ∧ (Anomaly S H p 0 ∨ Protected S H p 0)

def zone (S H : Family α) (p : Table α) : Bool := by
  classical
  exact decide (Anomaly S H p 0)

variable {Γ : Type*} [Fintype Γ]

/-- A finite gene-tree law. The moment calculation needs only clade indicators. -/
structure GeneLaw (S : Family α) (Γ : Type*) [Fintype Γ] where
  trees : Γ → Family α
  subset : ∀ i, trees i ⊆ S
  w : Γ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1

abbrev Profile (m : ℕ) (Γ : Type*) := Fin m → Γ

variable {S : Family α} {m : ℕ}

def population (L : GeneLaw S Γ) : Table α := empirical L.w L.trees

def sampleWeight (L : GeneLaw S Γ) (ω : Profile m Γ) : ℝ :=
  ∏ i, L.w (ω i)

def observed (L : GeneLaw S Γ) (ω : Profile m Γ) : Table α :=
  fun A => (∑ i, if A ∈ L.trees (ω i) then (1 : ℝ) else 0) / m

def meanSize (L : GeneLaw S Γ) : ℝ := ∑ i, L.w i * (L.trees i).card

abbrev Rule (α Γ : Type*) := ∀ m, Profile m Γ → Family α

def Valid (L : GeneLaw S Γ) (G : Rule α Γ) : Prop :=
  ∀ m ω, Greedy S (observed L ω) (G m ω)

abbrev Test := Bool → Bool → Bool

def testValue (f : Test) (x y : Bool) : ℝ := if f x y then 1 else 0

/-- The test reads the error indicators for the hybrid and greedy estimates. -/
def rate (U : Finset α) (H : Family α) (L : GeneLaw S Γ) (G : Rule α Γ)
    (τ : ℕ → ℝ) (f : Test) (m : ℕ) : ℝ :=
  weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
    (fun ω => testValue f (decide (hybrid U S (observed L ω) (τ m) ≠ H)) (decide (G m ω ≠ H)))

structure Schedule (τ : ℕ → ℝ) : Prop where
  pos : ∀ᶠ m in atTop, 0 < τ m
  small : Tendsto τ atTop (𝓝 0)
  large : Tendsto (fun m : ℕ => (m : ℝ) * (τ m)^2) atTop atTop

def hybridError : Test := fun x _ => x
def greedyError : Test := fun _ y => y
def win : Test := fun x y => !x && y
def loss : Test := fun x y => x && !y

variable {Θ : Type*} [MeasurableSpace Θ]

def averageRate (ν : Measure Θ) (U : Finset α) (H : Θ → Family α) (L : Θ → GeneLaw S Γ)
    (G : Rule α Γ) (τ : ℕ → ℝ) (f : Test) (m : ℕ) : ℝ :=
  ∫ t, rate U (H t) (L t) G τ f m ∂ν

def zoneMass (ν : Measure Θ) (H : Θ → Family α) (L : Θ → GeneLaw S Γ) : ℝ :=
  ∫ t, if zone S (H t) (population (L t)) then (1 : ℝ) else 0 ∂ν

end SparseCladesChallenge
