module

public import LongIndelLength.Defs

@[expose] public section

namespace LongIndelLength

open MeasureTheory Finset

/-- A fixed candidate's mean table when fraction r of its matches are true. -/
noncomputable def independentMix {q : ℕ} (Q : JointTable q) (r : ℝ) : JointTable q :=
  Matrix.of fun i j => r * Q i j +
    (1 - r) * (∑ k, Q i k) * (∑ k, Q k j)

/-- Squared-jump budget using integrated per-start rates and the root-label count. -/
noncomputable def truncatedSecond (ν : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑' k, (min k L : ℕ) * ((k : ℝ) * ν k)

/-- Variables in one color class of the candidate matching. -/
def independentClass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (X : Fin m → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun X P ∧
    (∀ i, AEMeasurable (X i) P) ∧ (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)

/-- An empirical entry and its expectation expressed through the alternating color classes. -/
def pathFrequency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (obs : Ω → ℝ) (center : ℝ) : Prop :=
  ∃ m n : ℕ, m+n = T ∧ ∃ (X : Fin m → Ω → ℝ) (Y : Fin n → Ω → ℝ),
    independentClass P X ∧ independentClass P Y ∧
    (∀ ω, T * obs ω = (∑ i, X i ω) + ∑ j, Y j ω) ∧
    T * center = (∑ i, ∫ x, X i x ∂P) + ∑ j, ∫ x, Y j x ∂P

/-- A union bound for a determinant search over a finite family of candidate matchings. -/
noncomputable def searchFailure (candidates alphabet T : ℕ) (u : ℝ) : ℝ :=
  2 * (candidates : ℝ) * (alphabet : ℝ)^2 * Real.exp (-(T : ℝ)*u^2)

/-- Logarithmic search cost per root label at relative slack κ. -/
noncomputable def searchCost (κ : ℝ) : ℝ := 4 * κ * Real.log (Real.exp 1 * (1+κ)/(2*κ))

/-- Increasing matchings are specified by a subset of positions in each word. -/
abbrev WordMatch (N M T : ℕ) :=
  {s : Finset (Fin N) // s.card = T} × {s : Finset (Fin M) // s.card = T}

noncomputable def WordMatch.left {N M T : ℕ} (c : WordMatch N M T) : Fin T ↪o Fin N :=
  c.1.val.orderEmbOfFin c.1.property

noncomputable def WordMatch.right {N M T : ℕ} (c : WordMatch N M T) : Fin T ↪o Fin M :=
  c.2.val.orderEmbOfFin c.2.property

/-- A noncrossing partial bijection. -/
def orderedTruth {N M : ℕ} (R : Fin N → Fin M → Prop) : Prop :=
  ∀ i j a b, R i a → R j b → (i < j ↔ a < b)

noncomputable def observedEntry {N M q : ℕ} {Ω : Type*}
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q)
    (a b : Fin q) (i : Fin N) (j : Fin M) (ω : Ω) : ℝ :=
  if x i ω = a ∧ y j ω = b then 1 else 0

noncomputable def empiricalTable {N M q T : ℕ} {Ω : Type*}
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q)
    (ω : Ω) (c : WordMatch N M T) : JointTable q :=
  Matrix.of fun a b => (∑ i, observedEntry x y a b (c.left i) (c.right i) ω) / T

/-- Conditional pair law. Distinct matches using disjoint label sets have independent indicators. -/
def wordLaw {N M q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Fin N → Fin M → Prop) [DecidableRel R]
    (Q : JointTable q) (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) : Prop :=
  (∀ i j a b, (∫ ω, observedEntry x y a b i j ω ∂P) =
    if R i j then Q a b else (∑ k, Q a k) * (∑ k, Q k b)) ∧
  (∀ {t : ℕ} (f : Fin t ↪o Fin N) (g : Fin t ↪o Fin M),
    (∀ i j, R (f i) (g j) → i = j) → ∀ a b,
    independentClass P (fun i => observedEntry x y a b (f i) (g i)))

end LongIndelLength
