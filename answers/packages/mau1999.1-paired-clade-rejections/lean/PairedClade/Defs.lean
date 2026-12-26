import Mathlib

open MeasureTheory
open scoped BigOperators

namespace PairedClade

noncomputable def hit {X : Type*} (A : Set X) (x : X) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x

noncomputable def firstAccept {X : Type*} (w : X → ℝ) (x z : X) : ℝ :=
  if 0 < w x then min 1 (w z / w x) else 0

noncomputable def commonRejection {X : Type*} (w : X → ℝ) (swap : X → X) (x z : X) : ℝ :=
  min (1 - firstAccept w x z) (1 - firstAccept w (swap x) (swap z))

noncomputable def rejectionMass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (q : X → X → ℝ) (swap : X → X) (x : X) : ℝ :=
  ∫ z, q x z * commonRejection w swap x z ∂μ

noncomputable def addedMass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (q : X → X → ℝ) (swap : X → X)
    (eligible : X → Bool) (x : X) : ℝ :=
  if eligible x then firstAccept w x (swap x) * rejectionMass μ w q swap x else 0

noncomputable def baseline {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (q : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  (∫ z, q x z * firstAccept w x z * hit A z ∂μ) +
    (1 - ∫ z, q x z * firstAccept w x z ∂μ) * hit A x

noncomputable def updated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (q : X → X → ℝ) (swap : X → X)
    (eligible : X → Bool) (x : X) (A : Set X) : ℝ :=
  baseline μ w q x A + addedMass μ w q swap eligible x * (hit A (swap x) - hit A x)

/-- The unnormalized reference density can be zero outside the clock prior. -/
structure Chart (X : Type*) [MeasurableSpace X] where
  reference : Measure X
  weight : X → ℝ
  proposal : X → X → ℝ
  swap : X → X
  eligible : X → Bool
  reference_sigmaFinite : SigmaFinite reference
  weight_measurable : Measurable weight
  weight_integrable : Integrable weight reference
  weight_nonneg : ∀ x, 0 ≤ weight x
  weight_pos_mass : 0 < ∫ x, weight x ∂reference
  proposal_measurable : Measurable (fun p : X × X => proposal p.1 p.2)
  proposal_nonneg : ∀ x z, 0 ≤ proposal x z
  proposal_integrable : ∀ x, Integrable (proposal x) reference
  proposal_unit : ∀ x, 0 < weight x → (∫ z, proposal x z ∂reference) = 1
  proposal_symmetric : ∀ x z, proposal x z = proposal z x
  proposal_equivariant : ∀ x z, proposal (swap x) (swap z) = proposal x z
  swap_preserving : MeasurePreserving swap reference reference
  swap_involutive : Function.Involutive swap
  eligibility_measurable : Measurable eligible
  eligibility_invariant : ∀ x, eligible (swap x) = eligible x

noncomputable def Chart.original {X : Type*} [MeasurableSpace X] (p : Chart X) : X → Set X → ℝ :=
  baseline p.reference p.weight p.proposal

noncomputable def Chart.modified {X : Type*} [MeasurableSpace X] (p : Chart X) : X → Set X → ℝ :=
  updated p.reference p.weight p.proposal p.swap p.eligible

def reversible {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (K : X → Set X → ℝ) : Prop :=
  ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
    (∫ x in A, w x * K x B ∂μ) = ∫ x in B, w x * K x A ∂μ

def dominatesOffDiagonal {X : Type*} [MeasurableSpace X]
    (before after : X → Set X → ℝ) : Prop :=
  ∀ x (A : Set X), MeasurableSet A → x ∉ A → before x A ≤ after x A

noncomputable def mean (count : ℕ) (values : Fin count → ℝ) : ℝ :=
  (∑ i, values i) / (count : ℝ)

/-- A finite uniform redraw of the planar representation before each physical move. -/
noncomputable def projected {Tree X : Type*} {count : ℕ}
    (decode : X → Tree) (represent : Tree → Fin count → X) (K : X → Set X → ℝ)
    (t : Tree) (A : Set Tree) : ℝ :=
  mean count (fun i => K (represent t i) (decode ⁻¹' A))

noncomputable def reflectedFactor (δ x z : ℝ) : ℝ :=
  if 0 < x ∧ 0 < z then
    ((if |x - z| < δ then 1 else 0) + (if x + z < δ then 1 else 0)) / (2 * δ)
  else 0

abbrev Heights := ℝ × ℝ
abbrev Base := Fin 4

noncomputable def tripletProposal (x z : Heights) : ℝ :=
  reflectedFactor (1 / 16) x.1 z.1 * reflectedFactor (1 / 16) x.2 z.2

def swapHeights (x : Heights) : Heights := (x.2, x.1)

/-- Uniform-frequency HKY with multiplier 2, using transversion rate 1
    and ordering A, G, C, T. The choice fixes the time units. -/
noncomputable def transition (time : ℝ) (a b : Base) : ℝ :=
  if a = b then (1 + Real.exp (-4 * time) + 2 * Real.exp (-6 * time)) / 4
  else if a.val / 2 = b.val / 2 then
    (1 + Real.exp (-4 * time) - 2 * Real.exp (-6 * time)) / 4
  else (1 - Real.exp (-4 * time)) / 4

noncomputable def site (young old : ℝ) (a b c : Base) : ℝ :=
  ∑ root : Base, ∑ ancestor : Base,
    (1 / 4 : ℝ) * transition (old - young) root ancestor *
    transition young ancestor a * transition young ancestor b * transition old root c

def columnBase (siteIndex leaf : Fin 3) : Base :=
  if siteIndex = leaf then 2 else 0

/-- Flat ages in the clock prior. On either side of the diagonal, the first two
    arguments of `site` correspond to the current cherry. -/
noncomputable def tripletWeight (x : Heights) : ℝ :=
  let young := min x.1 x.2
  let old := max x.1 x.2
  if 0 < young ∧ young < old ∧ old < 1 then
    ∏ i : Fin 3, if x.1 < x.2 then
      site young old (columnBase i 0) (columnBase i 1) (columnBase i 2)
    else
      site young old (columnBase i 1) (columnBase i 2) (columnBase i 0)
  else 0

def otherCherry (x : Heights) : Set Heights := {z | (x.1 < x.2 ∧ z.2 < z.1) ∨ (x.2 < x.1 ∧ z.1 < z.2)}

def nearPriorEdge (x : Heights) : Prop :=
  (1 / 4 ≤ min x.1 x.2 ∧ min x.1 x.2 ≤ 1 / 3) ∧ (31 / 32 ≤ max x.1 x.2 ∧ max x.1 x.2 < 1)

end PairedClade
