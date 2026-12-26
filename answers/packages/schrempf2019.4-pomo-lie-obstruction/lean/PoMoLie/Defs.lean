import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators Matrix
namespace PoMoLie
abbrev AllelePair (K : ℕ) := {p : Fin K × Fin K // p.1 < p.2}
/-- `m = N - 2`: fixed states and `N - 1` polymorphic states per allele pair. -/
abbrev State (K m : ℕ) := Fin K ⊕ (AllelePair K × Fin (m + 1))
abbrev Mat (K m : ℕ) := Matrix (State K m) (State K m) ℝ
abbrev fixed {K m : ℕ} (a : Fin K) : State K m := Sum.inl a
abbrev poly {K m : ℕ} (e : AllelePair K) (i : Fin (m + 1)) : State K m := Sum.inr (e, i)
/-- Mutation rates already include any population-size factor. -/
abbrev MutationRates (K : ℕ) := Fin K → Fin K → ℝ
/-- Boundary mutation, with row-source convention. -/
def mutation {K m : ℕ} (μ : MutationRates K) : Mat K m := fun s t =>
  match s, t with
  | Sum.inr _, _ => 0
  | Sum.inl a, Sum.inl b => if a = b then -(∑ j : Fin K, if a = j then 0 else μ a j) else 0
  | Sum.inl a, Sum.inr (e, i) =>
      if a = e.val.1 ∧ i.val = 0 then μ e.val.1 e.val.2
      else if a = e.val.2 ∧ i.val = m then μ e.val.2 e.val.1 else 0
/-- Moran drift from a state with `i + 1` copies of the larger allele. -/
def moranRate (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  ((i.val : ℝ) + 1) * ((m : ℝ) + 1 - i.val) / ((m : ℝ) + 2)
/-- Chain drift with arbitrary per-state rates; specializes to Moran drift. -/
def drift {K m : ℕ} (r : Fin (m + 1) → ℝ) : Mat K m := fun s t =>
  match s, t with
  | Sum.inl _, _ => 0
  | Sum.inr (e, i), Sum.inl a =>
      if (i.val = 0 ∧ a = e.val.1) ∨ (i.val = m ∧ a = e.val.2) then r i else 0
  | Sum.inr (e, i), Sum.inr (f, j) =>
      if e ≠ f then 0
      else if i = j then -2 * r i
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then r i else 0
/-- Full PoMo generator with drift scale `d`. -/
def generator {K m : ℕ} (r : Fin (m + 1) → ℝ) (d : ℝ)
    (μ : MutationRates K) : Mat K m := d • drift r + mutation μ
/-- Ordinary matrix commutator. -/
def commutator {K m : ℕ} (Q R : Mat K m) : Mat K m := Q * R - R * Q
/-- A linear space closed under commutators. -/
def BracketClosed {K m : ℕ} (L : Submodule ℝ (Mat K m)) : Prop :=
  ∀ Q ∈ L, ∀ R ∈ L, commutator Q R ∈ L
/-- Part of the original PoMo support: no direct two-count mutation from a fixed state. -/
def PoMoSupport {K m : ℕ} (Q : Mat K m) : Prop :=
  ∀ (e : AllelePair K) (i : Fin (m + 1)), i.val ≠ 0 →
    Q (fixed e.val.1) (poly e i) = 0
/-- All neutral-drift PoMo matrices, allowing signed rates for their linear span. -/
def PoMoSpace {K m : ℕ} (r : Fin (m + 1) → ℝ) : Set (Mat K m) :=
  {Q | ∃ d : ℝ, ∃ μ : MutationRates K, Q = generator r d μ}

/-- The column space reachable from fixed-state basis vectors by repeated drift. -/
def fixedReachable {K m : ℕ} (r : Fin (m + 1) → ℝ) :
    Submodule ℝ (State K m → ℝ) :=
  Submodule.span ℝ {v | ∃ a : Fin K, ∃ j : ℕ,
    v = (drift r ^ j) *ᵥ Pi.single (fixed a) 1}

/-- Matrices whose columns lie in a prescribed subspace. -/
def imagePart {K m : ℕ} (W : Submodule ℝ (State K m → ℝ)) :
    Submodule ℝ (Mat K m) where
  carrier := {A | ∀ j, (fun i => A i j) ∈ W}
  zero_mem' := by
    intro j
    exact W.zero_mem
  add_mem' := by
    intro A B hA hB j
    exact W.add_mem (hA j) (hB j)
  smul_mem' := by
    intro c A hA j
    exact W.smul_mem c (hA j)

/-- A Lie envelope retaining the quotient action of the common drift matrix. -/
def columnEnvelope {K m : ℕ} (r : Fin (m + 1) → ℝ) : Submodule ℝ (Mat K m) :=
  Submodule.span ℝ {drift r} ⊔ imagePart (fixedReachable r)

/-- The smallest real Lie subspace containing every boundary-mutation PoMo generator. -/
def generatedPoMo {K m : ℕ} (r : Fin (m + 1) → ℝ) : Submodule ℝ (Mat K m) :=
  sInf {L : Submodule ℝ (Mat K m) | BracketClosed L ∧
    ∀ (d : ℝ) (μ : MutationRates K), generator r d μ ∈ L}

end PoMoLie
-- END SHARED DEFINITIONS
