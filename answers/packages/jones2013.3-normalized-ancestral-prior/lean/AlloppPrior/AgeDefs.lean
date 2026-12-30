module
public import AlloppPrior.Defs

@[expose] public noncomputable section
namespace AlloppPrior
open MeasureTheory
open scoped ENNReal

/-- Successive Lebesgue integrals in the nonnegative chronological gaps. -/
def gapMass : ℕ → (List ℝ → ℝ) → ℝ≥0∞
  | 0, f => ENNReal.ofReal (f [])
  | m + 1, f => ∫⁻ x : ℝ, if 0 ≤ x then gapMass m (fun xs => f (x :: xs)) else 0

/-- Product of exponential scores at the actual ages, starting at age b. -/
def ageProduct (r : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 1
  | b, x :: xs => r * Real.exp (-(r * (b + x))) * ageProduct r (b + x) xs

def ageWeight (w : List Event → ℝ) (es : List Event) : ℝ :=
  w es / (es.length.factorial : ℝ)

def ageNormalizer (w : List Event → ℝ) (hs : List (List Event)) : ℝ :=
  (hs.map (ageWeight w)).sum

def agePrior (r : ℝ) (w : List Event → ℝ) (hs : List (List Event))
    (es : List Event) (xs : List ℝ) : ℝ :=
  (w es / ageNormalizer w hs) * ageProduct r 0 xs

/-- A path is legal whenever its indices exist and it ends at the ancestral diploid. -/
inductive Complete : ℕ → ℕ → List Event → Prop where
  | stop : Complete 1 0 []
  | step {d t : ℕ} {e : Event} {es : List Event} :
      legal d t e → Complete (nextD d e) (nextT t e) es → Complete d t (e :: es)

/-- Weighted sum over complete event sequences, with remaining suffix weight g. -/
def ageDP (g : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, d, t, h => if d = 1 ∧ t = 0 then g h else 0
  | n + 1, d, t, h =>
      if d = 1 ∧ t = 0 then g h else
      d.choose 2 * ageDP g n (d - 1) t h +
      t.choose 2 * ageDP g n d (t - 1) h +
      t * ageDP g n (d + 2) (t - 1) (h + 1)

def dimensionWeight (d t : ℕ) (v : ℕ → ℝ) (h : ℕ) : ℝ :=
  v h / ((d + t + 2 * h - 1).factorial : ℝ)

end AlloppPrior
