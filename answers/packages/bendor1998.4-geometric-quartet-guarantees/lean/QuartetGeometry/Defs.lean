module
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace QuartetGeometry

/-- Contribution on a single queried pair, when its three rectangle matching
    probabilities are `a`, `b` and `c`. The first matching is requested. -/
def coeff (a b c : ℝ) : ℝ := 2*a-b-c

/-- Unit-weight interior cells, evaluated at one arbitrary pair. -/
def interior (k : ℕ) (d : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
    coeff (d (i+1) j) (d i (j+1)) (d i j)

/-- Boundary correction evaluated on that same pair. -/
def boundary (k : ℕ) (d : ℕ → ℕ → ℝ) : ℝ :=
  2*(∑ j ∈ Finset.range k, (d 0 j - d k j)) +
    ∑ i ∈ Finset.range k, (d i k - d i 0)

/-- Color tuples of a fixed sum used to select just one resolution
    per lifted four-set. -/
structure Colors (G : Type*) where
  a : G
  b : G
  c : G
  d : G
  deriving DecidableEq

def colorSum {G : Type*} [AddCommGroup G] (q : Colors G) : G :=
  q.a + q.b + q.c + q.d

def xScore (k : ℝ) : ℝ := k^2+k/3
def yScore (k : ℝ) : ℝ := 4*k/3
def total (k : ℝ) : ℝ := k^2+3*k

/-- An elementary telescoping function used in the square of dyadic cells. -/
def delta (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i+1) - f i

/-- Binary XOR on a word, with most significant coordinates ordered first. -/
def toggle {n : ℕ} (p q : Fin n → Bool) : Fin n → Bool :=
  fun t => Bool.xor (p t) (q t)

def shell {n : ℕ} (i : Fin n) (p : Fin n → Bool) : Prop :=
  p i = true ∧ ∀ j, j < i → p j = false

/-- Original unit-vector objective evaluated at its two within and four cross
    inner products, before multiplication by the observation weight. -/
def localObjective (ab cd ac ad bc bd : ℝ) : ℝ :=
  ab+cd-(ac+ad+bc+bd)/2

end QuartetGeometry
-- END SHARED DEFINITIONS
