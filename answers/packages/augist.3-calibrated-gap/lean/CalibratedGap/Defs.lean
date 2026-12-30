module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace CalibratedGap

abbrev Score (U : Type) := U → ℤ
abbrev Row := Fin 3 → ℕ

def relative {U : Type} (s : U) (v : Score U) : Score U :=
  fun t => v t - v s

noncomputable def minimum {U : Type} (A : Finset U) (hA : A.Nonempty)
    (v : Score U) : ℤ :=
  (A.image v).min' (hA.image v)

noncomputable def gap {U : Type} [Fintype U] (A : Finset U)
    (hA : A.Nonempty) (v : Score U) : ℤ :=
  minimum A hA v - minimum Finset.univ (hA.mono (Finset.subset_univ A)) v

def histogram {U : Type} [Fintype U] [DecidableEq U]
    (vectors : List (Score U)) (z : Score U) : ℕ :=
  vectors.count z

def countAt {L : ℕ} (draw : Fin L → Fin 3) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => draw i = j)).card

def tripleGap {L : ℕ} (draw : Fin L → Fin 3) : ℤ :=
  max 0 (max ((countAt draw 1 : ℤ) - countAt draw 0)
             ((countAt draw 2 : ℤ) - countAt draw 0))

def mismatchLoss {L : ℕ} (draw : Fin L → Fin 3) (j : Fin 3) : ℤ :=
  ∑ i : Fin L, if draw i = j then 0 else 1

def towardNull (before after : Row) : Prop :=
  (∑ j, after j) = (∑ j, before j) ∧
  after 1 ≤ before 1 ∧ after 2 ≤ before 2

noncomputable def meanGap {L : ℕ} (banks : Fin L → Row) : ℝ :=
  ∑ draw : Fin L → Fin 3, (tripleGap draw : ℝ) *
    ∏ i : Fin L, (banks i (draw i) : ℝ) / (∑ j : Fin 3, (banks i j : ℝ))

noncomputable def orbit (b : Row) : Finset Row :=
  Finset.univ.image fun p : Equiv.Perm (Fin 3) => b ∘ p

abbrev Ref {L : ℕ} (b : Fin L → Row) := (i : Fin L) → ↥(orbit (b i))

def refBanks {L : ℕ} {b : Fin L → Row} (w : Ref b) : Fin L → Row :=
  fun i => (w i).val

noncomputable def nullRowMass (x : ℝ) (f : ℕ → ℝ) (b : Row) : ℝ :=
  (x / 3) * (∑ j : Fin 3, f (b j)) + (1 - x) * f (b 0)

def ConditionalBankLaw (b : Row) (f : ℕ → ℝ) : Prop :=
  Monotone f ∧ (∀ j, 0 ≤ f (b j)) ∧
    ∀ z : Fin 3, ∑ v ∈ orbit b, f (v z) = 1

def MonotoneEvidence {L : ℕ} (T : (Fin L → Row) → ℝ) : Prop :=
  ∀ before after, (∀ i, towardNull (before i) (after i)) → T after ≤ T before

noncomputable def nullLaw {L : ℕ} {b : Fin L → Row} (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (w : Ref b) : ℝ :=
  ∏ i : Fin L, nullRowMass (x i) (f i) (refBanks w i)

noncomputable def referenceP {L : ℕ} {b : Fin L → Row}
    (T : (Fin L → Row) → ℝ) (w : Ref b) : ℝ :=
  (∑ y : Ref b, if T (refBanks w) ≤ T (refBanks y) then 1 else 0) /
    (Fintype.card (Ref b) : ℝ)

noncomputable def monteCarloP {L M : ℕ} {b : Fin L → Row}
    (T : (Fin L → Row) → ℝ) (w : Ref b) (rep : Fin M → Ref b) : ℝ :=
  (1 + ∑ m : Fin M, if T (refBanks w) ≤ T (refBanks (rep m)) then 1 else 0) /
    (M + 1 : ℝ)

noncomputable def variance {Ω : Type} [Fintype Ω]
    (μ X : Ω → ℝ) : ℝ :=
  ∑ w, μ w * (X w - ∑ v, μ v * X v)^2

def kingmanRate (j : ℕ) : ℕ := j * (j - 1) / 2

noncomputable def mergerMass (ell : ℕ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-(kingmanRate ell : ℝ) * t)
  | r + 1, t =>
      ∫ u in (0 : ℝ)..t, Real.exp (-(kingmanRate (ell+r+1) : ℝ) * u) *
        mergerMass ell r (t-u)

abbrev Coeff (d : ℕ) := (Fin d → ℕ) →₀ ℚ

noncomputable def eval {d : ℕ} (P : Coeff d) (x : Fin d → ℝ) : ℝ :=
  P.sum fun ex c => (c : ℝ) * ∏ j : Fin d, x j ^ ex j

noncomputable def modulus {d : ℕ} (P : Coeff d) : ℝ :=
  P.sum fun ex c => |(c : ℝ)| * ∑ j : Fin d, (ex j : ℝ)

def Cube {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ 1

noncomputable def tail {Ω : Type} [Fintype Ω] (μ score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ w, if t ≤ score w then μ w else 0

end CalibratedGap
