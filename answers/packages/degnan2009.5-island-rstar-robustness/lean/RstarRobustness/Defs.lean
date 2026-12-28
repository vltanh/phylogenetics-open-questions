import Mathlib

noncomputable section

/-! Explicit finite-state and finite-simplex definitions for the manuscript.
The CTMC interpretation is the standard forward-equation interpretation of the
displayed generator, not an assumed topology-probability formula. -/

-- BEGIN SHARED DEFINITIONS
namespace RstarRobustness

abbrev Triple := Fin 3

def sum3 (v : Triple → ℝ) : ℝ := v 0 + v 1 + v 2

/-- Transient occupancy masses: all together, exactly the indexed pair together,
or all three lineages in distinct demes. -/
structure Mass where
  together : ℝ
  pair : Triple → ℝ
  apart : ℝ

def decayRate (d c m : ℝ) : ℝ := c + 2 * d * m

def togetherRate (d c m : ℝ) (x : Mass) : ℝ :=
  m * sum3 x.pair - (3 * (d - 1) * m + 3 * c) * x.together

def pairRate (d c m : ℝ) (x : Mass) (i : Triple) : ℝ :=
  (d - 1) * m * x.together + m * (sum3 x.pair - x.pair i) +
    2 * m * x.apart - (c + (2 * d - 1) * m) * x.pair i

def apartRate (d c m : ℝ) (x : Mass) : ℝ :=
  2 * (d - 2) * m * sum3 x.pair - 6 * m * x.apart

def absorptionRate (c : ℝ) (x : Mass) (i : Triple) : ℝ :=
  c * (x.together + x.pair i)

/-- Only the two types of coordinates needed by the contrast proof. The other
forward equations are displayed and mass conservation is proved separately. -/
def PairEvolution (d c m : ℝ) (x : ℝ → Mass) (z : ℝ → Triple → ℝ) : Prop :=
  (∀ t i, HasDerivAt (fun u => (x u).pair i) (pairRate d c m (x t) i) t) ∧
  (∀ t i, HasDerivAt (fun u => z u i) (absorptionRate c (x t) i) t)

def attenuation (d c m t : ℝ) : ℝ := Real.exp (-(decayRate d c m) * t)

def epochBias (d c m t : ℝ) : ℝ :=
  c / decayRate d c m * (1 - attenuation d c m t)

/-- Uniformly resolve every lineage configuration that survives the structured
phase. This is the exchangeable panmictic tail. -/
def finished (z : Triple → ℝ) (i : Triple) : ℝ := z i + (1 - sum3 z) / 3

/-- The remaining initial occupancy mass is in together/apart states; both
states are invariant under all relabelings of the three lineages. -/
def Admissible (w : Triple → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ sum3 w ≤ 1

def Simplex (v : Triple → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ sum3 v = 1

def ancestral (b : ℝ) (w : Triple → ℝ) (i : Triple) : ℝ :=
  1 / 3 + b * (w i - sum3 w / 3)

/-- `s` is survival through the correct-pair-only phase; `w` is conditional
occupancy given that survival, not an unconditional population law. -/
def observed (truth : Triple) (s b : ℝ) (w : Triple → ℝ) (i : Triple) : ℝ :=
  (if i = truth then 1 - s else 0) + s * ancestral b w i

def base (s b : ℝ) : ℝ := s * (1 - b) / 3

def triangle (truth : Triple) (s b : ℝ) (v : Triple → ℝ) (i : Triple) : ℝ :=
  base s b + (if i = truth then 1 - s else 0) + s * b * v i

def unit (i : Triple) : Triple → ℝ := fun j => if j = i then 1 else 0

def fill (w : Triple → ℝ) (i : Triple) : ℝ := w i + (1 - sum3 w) / 3

def Image (truth : Triple) (s b : ℝ) (q : Triple → ℝ) : Prop :=
  ∃ w, Admissible w ∧ observed truth s b w = q

def StrictWins (truth : Triple) (q : Triple → ℝ) : Prop :=
  ∀ j, j ≠ truth → q j < q truth

def UniformWins (truth : Triple) (s b : ℝ) : Prop :=
  ∀ w, Admissible w → StrictWins truth (observed truth s b w)

/-- An epoch is encoded by its nonnegative contrast attenuation and its
coalescence-to-total-contrast-rate ratio. -/
structure Epoch where
  e : ℝ
  r : ℝ

def Valid (a : Epoch) : Prop := 0 ≤ a.e ∧ a.e ≤ 1 ∧ 0 ≤ a.r ∧ a.r ≤ 1

def bias : List Epoch → ℝ
  | [] => 0
  | a :: xs => a.r * (1 - a.e) + a.e * bias xs

def atten : List Epoch → ℝ
  | [] => 1
  | a :: xs => a.e * atten xs

def epoch (d c m t : ℝ) : Epoch :=
  ⟨attenuation d c m t, c / decayRate d c m⟩

/-- Chronological evolution of one unresolved contrast and its already
absorbed contrast. The first listed epoch acts first. -/
def evolve : List Epoch → ℝ × ℝ → ℝ × ℝ
  | [], z => z
  | a :: xs, z => evolve xs (a.e * z.1, z.2 + a.r * (1 - a.e) * z.1)

end RstarRobustness
-- END SHARED DEFINITIONS
