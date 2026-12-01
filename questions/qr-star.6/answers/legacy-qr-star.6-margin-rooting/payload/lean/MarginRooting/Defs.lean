import MarginRooting.TableData

open scoped BigOperators

namespace MarginRooting

-- BEGIN SHARED DEFINITIONS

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
