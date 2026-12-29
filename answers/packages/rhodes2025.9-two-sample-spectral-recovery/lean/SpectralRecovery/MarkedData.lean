module

public import SpectralRecovery.Observation
public import SpectralRecovery.SwitchData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Marked
noncomputable section
open scoped Classical

open MeasureTheory Sequence

def wait (r t : ℝ) := Real.exp (-r*t)

def step (r : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s * wait r (t-s)

/-- An ordered list of within-epoch holding stages.
All merger intensities that multiply the waiting integrals are in the path weight. -/
inductive Path : Finset ℝ → (ℝ → ℝ) → Prop
  | one (r : ℝ) : Path {r} (wait r)
  | next {P : Finset ℝ} {f : ℝ → ℝ} (r : ℝ) (h : Path P f)
      (lt : ∀ s ∈ P, r < s) : Path (insert r P) (step r f)

inductive Expansion (P : Finset ℝ) : (ℝ → ℝ) → Prop
  | basis (r : ℝ) (hr : r ∈ P) : Expansion P (wait r)
  | add {f g} (h : Expansion P f) (h' : Expansion P g) : Expansion P (fun t => f t + g t)
  | scale (a : ℝ) {f} (h : Expansion P f) : Expansion P (fun t => a*f t)

/-- Integrate over the age of the first merger joining the marked labels.
Time is measured in units of the pair clock. -/
def integrate (a : ℝ) (b : Option ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  ∫ t, (ExpEdge.mk 1 a b 1).life.indicator f t * Real.exp (-t)^k

def phase (a : ℝ) (b : Option ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  f (t-a) * g (b.getD 0 - t)

/-- The endpoint nodes and all possible differences of holding rates may
be shared among paths. At an infinite upper endpoint the future weight is
independent of the marked age. -/
inductive Axis (X R : Finset ℝ) : Sequence → Prop
  | zero : Axis X R 0
  | term (a : ℝ) (b : Option ℝ) (P Q : Finset ℝ) (f g : ℝ → ℝ)
      (ha : Real.exp (-a) ∈ X) (hb : ∀ d, b = some d → a < d ∧ Real.exp (-d) ∈ X)
      (hinf : b = none → Q = {0})
      (pre : Path P f) (post : Path Q g)
      (diff : ∀ u ∈ P, ∀ v ∈ Q, v < u ∧ u-v ∈ R) :
      Axis X R (integrate a b (phase a b f g))
  | add {f g} (h : Axis X R f) (h' : Axis X R g) : Axis X R (fun k => f k + g k)
  | scale (a : ℝ) {f} (h : Axis X R f) : Axis X R (fun k => a*f k)

inductive Fractions (X R : Finset ℝ) : Sequence → Prop
  | zero : Fractions X R 0
  | basis (x r : ℝ) (hx : x ∈ X) (hr : r ∈ R) :
      Fractions X R (fun k => x^k/((k:ℝ)+r))
  | add {f g} (h : Fractions X R f) (h' : Fractions X R g) :
      Fractions X R (fun k => f k + g k)
  | scale (a : ℝ) {f} (h : Fractions X R f) : Fractions X R (fun k => a*f k)

def denominator (R : Finset ℝ) (k : ℕ) := ∏ r ∈ R, ((k:ℝ)+r)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

def Histories (A H : ℕ) (F : (ι → ℕ) → ℝ) : Prop :=
  ∀ i m, ∃ X R : Finset ℝ, X.card ≤ A ∧ R.card ≤ H ∧ (∀ r ∈ R, 0 < r) ∧
    Axis X R (fun k => F (Function.update m i k))

def scores (μ : Measure Ω) (X : ι → Contrast Ω) (k : ι → ℕ) :=
  ∫ w, ∏ i, conditionalMoment ((X i).z w) (k i) ∂μ

def orthant (μ : Measure Ω) (X : ι → Contrast Ω) (q : ι → ℝ) :=
  ∫ w, ∏ i, below (q i) ((X i).z w) ∂μ

def partialTest (s : Finset ι) (X : ι → Contrast Ω) (q : ι → ℝ) (k : ι → ℕ)
    (w : Ω) (i : ι) :=
  if i ∈ s then below (q i) ((X i).z w) else (X i).z w ^ k i

end
end SpectralRecovery.Marked
