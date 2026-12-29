import Mathlib

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace MarginRooting
-- BEGIN SHARED DEFINITIONS

abbrev Root := Fin 105
abbrev Outcome := Fin 15

def rootShape (r : Root) : Fin 3 :=
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Vector (Fin 3) 105).get r

def rootClass (r : Root) (i : Outcome) : Fin 7 :=
  ((#v[
    #v[0, 1, 2, 3, 4, 5, 6, 6, 5, 6, 6, 4, 3, 6, 6],
    #v[0, 2, 1, 3, 5, 4, 6, 6, 4, 6, 6, 5, 3, 6, 6],
    #v[1, 0, 2, 6, 6, 5, 3, 4, 5, 6, 4, 6, 6, 3, 6],
    #v[2, 0, 1, 6, 6, 4, 3, 5, 4, 6, 5, 6, 6, 3, 6],
    #v[1, 2, 0, 6, 5, 6, 6, 4, 6, 3, 4, 5, 6, 6, 3],
    #v[2, 1, 0, 6, 4, 6, 6, 5, 6, 3, 5, 4, 6, 6, 3],
    #v[3, 4, 5, 0, 1, 2, 6, 6, 5, 6, 6, 4, 3, 6, 6],
    #v[3, 5, 4, 0, 2, 1, 6, 6, 4, 6, 6, 5, 3, 6, 6],
    #v[6, 6, 5, 1, 0, 2, 4, 3, 5, 4, 6, 6, 6, 6, 3],
    #v[6, 6, 4, 2, 0, 1, 5, 3, 4, 5, 6, 6, 6, 6, 3],
    #v[6, 5, 6, 1, 2, 0, 4, 6, 6, 4, 3, 5, 6, 3, 6],
    #v[6, 4, 6, 2, 1, 0, 5, 6, 6, 5, 3, 4, 6, 3, 6],
    #v[4, 3, 5, 6, 6, 5, 0, 1, 2, 6, 4, 6, 6, 3, 6],
    #v[5, 3, 4, 6, 6, 4, 0, 2, 1, 6, 5, 6, 6, 3, 6],
    #v[6, 6, 5, 4, 3, 5, 1, 0, 2, 4, 6, 6, 6, 6, 3],
    #v[6, 6, 4, 5, 3, 4, 2, 0, 1, 5, 6, 6, 6, 6, 3],
    #v[5, 6, 6, 4, 6, 6, 1, 2, 0, 4, 5, 3, 3, 6, 6],
    #v[4, 6, 6, 5, 6, 6, 2, 1, 0, 5, 4, 3, 3, 6, 6],
    #v[4, 5, 3, 6, 5, 6, 6, 4, 6, 0, 1, 2, 6, 6, 3],
    #v[5, 4, 3, 6, 4, 6, 6, 5, 6, 0, 2, 1, 6, 6, 3],
    #v[6, 5, 6, 4, 5, 3, 4, 6, 6, 1, 0, 2, 6, 3, 6],
    #v[6, 4, 6, 5, 4, 3, 5, 6, 6, 2, 0, 1, 6, 3, 6],
    #v[5, 6, 6, 4, 6, 6, 4, 5, 3, 1, 2, 0, 3, 6, 6],
    #v[4, 6, 6, 5, 6, 6, 5, 4, 3, 2, 1, 0, 3, 6, 6],
    #v[3, 4, 5, 3, 4, 5, 6, 6, 2, 6, 6, 1, 0, 6, 6],
    #v[3, 5, 4, 3, 5, 4, 6, 6, 1, 6, 6, 2, 0, 6, 6],
    #v[6, 6, 5, 6, 6, 5, 6, 6, 2, 3, 3, 0, 1, 4, 4],
    #v[6, 6, 4, 6, 6, 4, 6, 6, 1, 3, 3, 0, 2, 5, 5],
    #v[6, 5, 6, 6, 5, 6, 3, 3, 0, 6, 6, 2, 1, 4, 4],
    #v[6, 4, 6, 6, 4, 6, 3, 3, 0, 6, 6, 1, 2, 5, 5],
    #v[4, 3, 5, 6, 6, 2, 3, 4, 5, 6, 1, 6, 6, 0, 6],
    #v[5, 3, 4, 6, 6, 1, 3, 5, 4, 6, 2, 6, 6, 0, 6],
    #v[6, 6, 5, 6, 6, 2, 6, 6, 5, 3, 0, 3, 4, 1, 4],
    #v[6, 6, 4, 6, 6, 1, 6, 6, 4, 3, 0, 3, 5, 2, 5],
    #v[5, 6, 6, 3, 3, 0, 6, 5, 6, 6, 2, 6, 4, 1, 4],
    #v[4, 6, 6, 3, 3, 0, 6, 4, 6, 6, 1, 6, 5, 2, 5],
    #v[4, 5, 3, 6, 2, 6, 6, 1, 6, 3, 4, 5, 6, 6, 0],
    #v[5, 4, 3, 6, 1, 6, 6, 2, 6, 3, 5, 4, 6, 6, 0],
    #v[6, 5, 6, 6, 2, 6, 3, 0, 3, 6, 6, 5, 4, 4, 1],
    #v[6, 4, 6, 6, 1, 6, 3, 0, 3, 6, 6, 4, 5, 5, 2],
    #v[5, 6, 6, 3, 0, 3, 6, 2, 6, 6, 5, 6, 4, 4, 1],
    #v[4, 6, 6, 3, 0, 3, 6, 1, 6, 6, 4, 6, 5, 5, 2],
    #v[6, 6, 2, 4, 3, 5, 4, 3, 5, 1, 6, 6, 6, 6, 0],
    #v[6, 6, 1, 5, 3, 4, 5, 3, 4, 2, 6, 6, 6, 6, 0],
    #v[6, 6, 2, 6, 6, 5, 6, 6, 5, 0, 3, 3, 4, 4, 1],
    #v[6, 6, 1, 6, 6, 4, 6, 6, 4, 0, 3, 3, 5, 5, 2],
    #v[3, 3, 0, 5, 6, 6, 5, 6, 6, 2, 6, 6, 4, 4, 1],
    #v[3, 3, 0, 4, 6, 6, 4, 6, 6, 1, 6, 6, 5, 5, 2],
    #v[6, 2, 6, 4, 5, 3, 1, 6, 6, 4, 3, 5, 6, 0, 6],
    #v[6, 1, 6, 5, 4, 3, 2, 6, 6, 5, 3, 4, 6, 0, 6],
    #v[6, 2, 6, 6, 5, 6, 0, 3, 3, 6, 6, 5, 4, 1, 4],
    #v[6, 1, 6, 6, 4, 6, 0, 3, 3, 6, 6, 4, 5, 2, 5],
    #v[3, 0, 3, 5, 6, 6, 2, 6, 6, 5, 6, 6, 4, 1, 4],
    #v[3, 0, 3, 4, 6, 6, 1, 6, 6, 4, 6, 6, 5, 2, 5],
    #v[2, 6, 6, 1, 6, 6, 4, 5, 3, 4, 5, 3, 0, 6, 6],
    #v[1, 6, 6, 2, 6, 6, 5, 4, 3, 5, 4, 3, 0, 6, 6],
    #v[2, 6, 6, 0, 3, 3, 6, 5, 6, 6, 5, 6, 1, 4, 4],
    #v[1, 6, 6, 0, 3, 3, 6, 4, 6, 6, 4, 6, 2, 5, 5],
    #v[0, 3, 3, 2, 6, 6, 5, 6, 6, 5, 6, 6, 1, 4, 4],
    #v[0, 3, 3, 1, 6, 6, 4, 6, 6, 4, 6, 6, 2, 5, 5],
    #v[1, 1, 0, 4, 4, 3, 4, 4, 3, 2, 4, 4, 4, 4, 2],
    #v[1, 0, 1, 4, 3, 4, 2, 4, 4, 4, 4, 3, 4, 2, 4],
    #v[0, 1, 1, 2, 4, 4, 4, 3, 4, 4, 3, 4, 2, 4, 4],
    #v[0, 1, 1, 2, 3, 3, 4, 4, 3, 4, 4, 3, 2, 4, 4],
    #v[1, 0, 1, 4, 4, 3, 2, 3, 3, 4, 3, 4, 4, 2, 4],
    #v[1, 1, 0, 4, 3, 4, 4, 3, 4, 2, 3, 3, 4, 4, 2],
    #v[4, 4, 3, 1, 1, 0, 4, 4, 3, 4, 2, 4, 4, 2, 4],
    #v[4, 3, 4, 1, 0, 1, 4, 2, 4, 4, 4, 3, 4, 4, 2],
    #v[2, 4, 4, 0, 1, 1, 3, 4, 4, 3, 4, 4, 2, 4, 4],
    #v[2, 3, 3, 0, 1, 1, 4, 4, 3, 4, 4, 3, 2, 4, 4],
    #v[4, 4, 3, 1, 0, 1, 3, 2, 3, 3, 4, 4, 4, 4, 2],
    #v[4, 3, 4, 1, 1, 0, 3, 4, 4, 3, 2, 3, 4, 2, 4],
    #v[4, 4, 3, 4, 4, 3, 1, 1, 0, 4, 4, 2, 2, 4, 4],
    #v[3, 4, 4, 4, 2, 4, 1, 0, 1, 4, 3, 4, 4, 4, 2],
    #v[4, 2, 4, 3, 4, 4, 0, 1, 1, 3, 4, 4, 4, 2, 4],
    #v[3, 2, 3, 4, 4, 3, 0, 1, 1, 4, 3, 4, 4, 2, 4],
    #v[4, 4, 3, 3, 2, 3, 1, 0, 1, 3, 4, 4, 4, 4, 2],
    #v[3, 4, 4, 3, 4, 4, 1, 1, 0, 3, 3, 2, 2, 4, 4],
    #v[4, 3, 4, 4, 3, 4, 4, 4, 2, 1, 1, 0, 2, 4, 4],
    #v[3, 4, 4, 4, 4, 2, 4, 3, 4, 1, 0, 1, 4, 2, 4],
    #v[4, 4, 2, 3, 4, 4, 3, 4, 4, 0, 1, 1, 4, 4, 2],
    #v[3, 3, 2, 4, 3, 4, 4, 3, 4, 0, 1, 1, 4, 4, 2],
    #v[4, 3, 4, 3, 3, 2, 3, 4, 4, 1, 0, 1, 4, 2, 4],
    #v[3, 4, 4, 3, 4, 4, 3, 3, 2, 1, 1, 0, 2, 4, 4],
    #v[2, 4, 4, 2, 4, 4, 4, 4, 1, 4, 4, 1, 0, 3, 3],
    #v[2, 3, 3, 2, 3, 3, 4, 4, 1, 4, 4, 1, 0, 4, 4],
    #v[4, 4, 3, 4, 4, 3, 4, 4, 1, 2, 2, 0, 1, 3, 3],
    #v[4, 3, 4, 4, 3, 4, 2, 2, 0, 4, 4, 1, 1, 3, 3],
    #v[4, 2, 4, 4, 4, 1, 2, 4, 4, 4, 1, 4, 3, 0, 3],
    #v[3, 2, 3, 4, 4, 1, 2, 3, 3, 4, 1, 4, 4, 0, 4],
    #v[4, 4, 3, 4, 4, 1, 4, 4, 3, 2, 0, 2, 3, 1, 3],
    #v[3, 4, 4, 2, 2, 0, 4, 3, 4, 4, 1, 4, 3, 1, 3],
    #v[4, 4, 2, 4, 1, 4, 4, 1, 4, 2, 4, 4, 3, 3, 0],
    #v[3, 3, 2, 4, 1, 4, 4, 1, 4, 2, 3, 3, 4, 4, 0],
    #v[4, 3, 4, 4, 1, 4, 2, 0, 2, 4, 4, 3, 3, 3, 1],
    #v[3, 4, 4, 2, 0, 2, 4, 1, 4, 4, 3, 4, 3, 3, 1],
    #v[4, 4, 1, 3, 2, 3, 3, 2, 3, 1, 4, 4, 4, 4, 0],
    #v[4, 4, 1, 4, 4, 3, 4, 4, 3, 0, 2, 2, 3, 3, 1],
    #v[2, 2, 0, 3, 4, 4, 3, 4, 4, 1, 4, 4, 3, 3, 1],
    #v[4, 1, 4, 3, 3, 2, 1, 4, 4, 3, 2, 3, 4, 0, 4],
    #v[4, 1, 4, 4, 3, 4, 0, 2, 2, 4, 4, 3, 3, 1, 3],
    #v[2, 0, 2, 3, 4, 4, 1, 4, 4, 3, 4, 4, 3, 1, 3],
    #v[1, 4, 4, 1, 4, 4, 3, 3, 2, 3, 3, 2, 0, 4, 4],
    #v[1, 4, 4, 0, 2, 2, 4, 3, 4, 4, 3, 4, 1, 3, 3],
    #v[0, 2, 2, 1, 4, 4, 3, 4, 4, 3, 4, 4, 1, 3, 3]] : Vector (Vector (Fin 7) 15) 105).get r).get i

def classArrow (shape : Fin 3) (i j : Fin 7) : Bool :=
  match shape.val with
  | 0 => decide ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 6) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 4))
  | 1 => decide ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4))
  | _ => decide ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4))




def EqualPair (r : Root) (i j : Outcome) : Prop := rootClass r i = rootClass r j
def GreaterPair (r : Root) (i j : Outcome) : Prop :=
  classArrow (rootShape r) (rootClass r i) (rootClass r j) = true

instance (r : Root) (i j : Outcome) : Decidable (EqualPair r i j) :=
  inferInstanceAs (Decidable (rootClass r i = rootClass r j))

instance (r : Root) (i j : Outcome) : Decidable (GreaterPair r i j) :=
  inferInstanceAs (Decidable (classArrow (rootShape r) (rootClass r i) (rootClass r j) = true))

/-- The three direct reasons a false signature contradicts the true signature. -/
def Contradiction (r s : Root) : Prop := ∃ i j : Outcome,
  (EqualPair s i j ∧ GreaterPair r i j) ∨
  (GreaterPair s i j ∧ EqualPair r i j) ∨
  (GreaterPair s i j ∧ GreaterPair r j i)

def Population (r : Root) (p : Outcome → ℝ) (g : ℝ) : Prop :=
  (∀ i j, EqualPair r i j → p i = p j) ∧
  (∀ i j, GreaterPair r i j → g ≤ p i - p j)

def Close (e : ℝ) (p f : Outcome → ℝ) : Prop := ∀ i, |f i - p i| ≤ e

noncomputable def invariantResidual (r : Root) (f : Outcome → ℝ) (z : Outcome × Outcome) : ℝ :=
  if EqualPair r z.1 z.2 then |f z.1 - f z.2| else 0

noncomputable def orderResidual (r : Root) (τ : ℝ) (f : Outcome → ℝ)
    (z : Outcome × Outcome) : ℝ :=
  if GreaterPair r z.1 z.2 then τ + f z.2 - f z.1 else 0

/-- A maximum of all raw residuals and zero; there is no shape classifier or fitted weight. -/
noncomputable def localScore (r : Root) (τ : ℝ) (f : Outcome → ℝ) : ℝ :=
  max 0 (max
    (Finset.univ.sup' Finset.univ_nonempty (invariantResidual r f))
    (Finset.univ.sup' Finset.univ_nonempty (orderResidual r τ f)))

/-- The jointly observed rooted restrictions distinguish candidate root edges. -/
def RootIdentifying {E Q : Type*} (view : E → Q → Root) : Prop :=
  Function.Injective view

noncomputable def globalScore {E Q : Type*} [Fintype Q] [Nonempty Q]
    (view : E → Q → Root) (τ : ℝ) (f : Q → Outcome → ℝ) (r : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun q => localScore (view r q) τ (f q))

/-- Actual independent full-observation sampling. Coordinates within an observation may be dependent. -/
noncomputable def iidMeasure {Γ : Type*} [MeasurableSpace Γ]
    (ν : MeasureTheory.Measure Γ) (m : ℕ) : MeasureTheory.Measure (Fin m → Γ) :=
  MeasureTheory.Measure.pi (fun _ : Fin m => ν)

noncomputable def populationMean {Γ : Type*} [MeasurableSpace Γ]
    (ν : MeasureTheory.Measure Γ) (F : Γ → ℝ) : ℝ := ∫ x, F x ∂ν

noncomputable def empiricalMean {Γ : Type*} (F : Γ → ℝ) (m : ℕ)
    (w : Fin m → Γ) : ℝ := (∑ j : Fin m, F (w j)) / (m : ℝ)

noncomputable def populationFrequencies {Γ Q : Type*} [MeasurableSpace Γ]
    (ν : MeasureTheory.Measure Γ) (F : Q → Outcome → Γ → ℝ) : Q → Outcome → ℝ :=
  fun q i => populationMean ν (F q i)

noncomputable def empiricalFrequencies {Γ Q : Type*}
    (F : Q → Outcome → Γ → ℝ) (m : ℕ) (w : Fin m → Γ) : Q → Outcome → ℝ :=
  fun q i => empiricalMean (F q i) m w

/-- The true candidate fails to be the unique minimizer. This includes every wrong argmin decision. -/
def RootFailure {E Q Γ : Type*} [Fintype Q] [Nonempty Q]
    (view : E → Q → Root) (r : E) (τ : ℝ) (F : Q → Outcome → Γ → ℝ)
    (m : ℕ) (w : Fin m → Γ) : Prop :=
  ∃ s, r ≠ s ∧ globalScore view τ (empiricalFrequencies F m w) s ≤
    globalScore view τ (empiricalFrequencies F m w) r

noncomputable def confidenceRadius (qcount m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (30 * (qcount : ℝ) / δ) / (2 * (m : ℝ)))

-- END SHARED DEFINITIONS
end MarginRooting

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

open MarginRooting
namespace MarginRootingChallenge

variable {Γ E Q : Type*} [MeasurableSpace Γ] [Fintype Q] [Nonempty Q]

theorem all_signatures_separated (r s : Root) (hne : r ≠ s) : Contradiction r s := by
  sorry

theorem true_score_le {r : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hp : Population r p g) (hf : Close e p f) (he : 0 ≤ e) (hτ : τ ≤ g) :
    localScore r τ f ≤ 2 * e := by
  sorry

theorem false_score_ge {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ localScore s τ f := by
  sorry

theorem local_unique_minimum {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    localScore r τ f < localScore s τ f := by
  sorry

theorem true_global_score_le {view : E → Q → Root} {r : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 ≤ e) (hτg : τ ≤ g) :
    globalScore view τ f r ≤ 2 * e := by
  sorry

theorem false_global_score_ge {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ globalScore view τ f s := by
  sorry

theorem global_unique_minimum {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    globalScore view τ f r < globalScore view τ f s := by
  sorry

theorem global_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g)
    (hmin : ∀ a, globalScore view τ f s ≤ globalScore view τ f a) : s = r := by
  sorry

theorem five_error_bounds {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hg : 5 * e ≤ g) :
    globalScore view (5 * e) f r ≤ 2 * e ∧
      3 * e ≤ globalScore view (5 * e) f s := by
  sorry

theorem kappa_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e κ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hκ : 0 < κ)
    (hg : (4 + κ) * e ≤ g)
    (hmin : ∀ a, globalScore view ((4 + κ) * e) f s ≤
      globalScore view ((4 + κ) * e) f a) : s = r := by
  sorry

theorem iid_coordinate_deviation (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Γ → ℝ) (hF : Measurable F) (hbounded : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | e ≤ |empiricalMean F m w - populationMean ν F|} ≤
      2 * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  sorry

theorem iid_uniform_deviation {I : Type*} [Fintype I]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : I → Γ → ℝ) (hF : ∀ i, Measurable (F i))
    (hbounded : ∀ i x, F i x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | ∃ i, e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  sorry

theorem iid_root_failure_bound (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g e τ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) (m : ℕ) (hm : 0 < m) :
    (iidMeasure ν m).real {w | RootFailure view r τ F m w} ≤
      30 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  sorry

theorem confidence_radius_facts (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    0 < confidenceRadius qcount m δ ∧
      2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2 =
        Real.log (30 * (qcount : ℝ) / δ) ∧
      30 * (qcount : ℝ) * Real.exp
        (-2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2) = δ := by
  sorry

theorem confidence_margin_le_gap (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ g c : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hg : 0 < g) (hc : 0 ≤ c)
    (hbudget : c ^ 2 * Real.log (30 * (qcount : ℝ) / δ) / (2 * g ^ 2) ≤ (m : ℝ)) :
    c * confidenceRadius qcount m δ ≤ g := by
  sorry

theorem iid_root_confidence (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ c : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) (hc : 4 < c)
    (m : ℕ) (hm : 0 < m)
    (hbudget : c ^ 2 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (c * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  sorry

theorem iid_root_confidence_five (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (m : ℕ) (hm : 0 < m)
    (hbudget : 25 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  sorry

theorem iid_root_consistent (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m ∧ δ m < 1)
    (hδzero : Tendsto δ atTop (𝓝 0))
    (hradius : Tendsto
      (fun m => confidenceRadius (Fintype.card Q) m (δ m)) atTop (𝓝 0)) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m (δ m)) F m w})
      atTop (𝓝 0) := by
  sorry

theorem polynomial_confidence_valid {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (m : ℕ) :
    0 < δ / ((m : ℝ) + 1) ^ 2 ∧ δ / ((m : ℝ) + 1) ^ 2 < 1 := by
  sorry

theorem polynomial_confidence_vanishes (δ : ℝ) :
    Tendsto (fun m : ℕ => δ / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  sorry

theorem polynomial_confidence_radius_vanishes (qcount : ℕ) (hq : 0 < qcount)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => confidenceRadius qcount m (δ / ((m : ℝ) + 1) ^ 2))
      atTop (𝓝 0) := by
  sorry

theorem iid_root_consistent_polynomial (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r
        (5 * confidenceRadius (Fintype.card Q) m (δ / ((m : ℝ) + 1) ^ 2)) F m w})
      atTop (𝓝 0) := by
  sorry

end MarginRootingChallenge
