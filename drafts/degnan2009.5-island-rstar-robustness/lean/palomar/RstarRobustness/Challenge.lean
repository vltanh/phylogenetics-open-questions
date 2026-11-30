import Mathlib

noncomputable section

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

namespace RstarRobustnessChallenge
open RstarRobustness

/-- Lemma 2.1: transient contrast. Deliberate independent challenge hole. -/
theorem generator_contrast (d c m : ℝ) (x : Mass) (i j : Triple) :
    pairRate d c m x i - pairRate d c m x j =
      -(decayRate d c m) * (x.pair i - x.pair j) := by
  sorry

/-- Lemma 2.1: absorption contrast. Deliberate independent challenge hole. -/
theorem absorption_contrast (c : ℝ) (x : Mass) (i j : Triple) :
    absorptionRate c x i - absorptionRate c x j = c * (x.pair i - x.pair j) := by
  sorry

/-- Lemma 2.1: mass conservation. Deliberate independent challenge hole. -/
theorem mass_conservation (d c m : ℝ) (x : Mass) :
    togetherRate d c m x + sum3 (pairRate d c m x) + apartRate d c m x +
      sum3 (absorptionRate c x) = 0 := by
  sorry

/-- Theorem 2.2: homogeneous epoch. Deliberate independent challenge hole. -/
theorem epoch_contrast {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (i j : Triple) (t : ℝ) :
    (x t).pair i - (x t).pair j =
        attenuation d c m t * ((x 0).pair i - (x 0).pair j) ∧
    (z t i - z t j) - (z 0 i - z 0 j) =
        epochBias d c m t * ((x 0).pair i - (x 0).pair j) := by
  sorry

/-- Corollary 2.3: terminal topology law. Deliberate independent challenge hole. -/
theorem homogeneous_law {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (hz : ∀ i, z 0 i = 0) (t : ℝ) :
    finished (z t) = ancestral (epochBias d c m t) (x 0).pair := by
  sorry

/-- Lemma 3.1: admissible coefficients. Deliberate independent challenge hole. -/
theorem physical_epoch_valid {d c m t : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hk : 0 < decayRate d c m) :
    Valid (epoch d c m t) := by
  sorry

/-- Theorem 3.2: finite epoch composition. Deliberate independent challenge hole. -/
theorem evolve_formula (xs : List Epoch) (u v : ℝ) :
    evolve xs (u, v) = (atten xs * u, v + bias xs * u) := by
  sorry

/-- Theorem 3.2: concatenation. Deliberate independent challenge hole. -/
theorem bias_append (xs ys : List Epoch) :
    bias (xs ++ ys) = bias xs + atten xs * bias ys := by
  sorry

/-- Theorem 3.2: bias lies in [0,1]. Deliberate independent challenge hole. -/
theorem bias_bounds {xs : List Epoch} (h : ∀ a ∈ xs, Valid a) :
    0 ≤ bias xs ∧ bias xs ≤ 1 := by
  sorry

/-- Theorem 3.3: exact adjacent exchange. Deliberate independent challenge hole. -/
theorem epoch_swap (pre post : List Epoch) (a b : Epoch) :
    bias (pre ++ a :: b :: post) - bias (pre ++ b :: a :: post) =
      atten pre * (1 - a.e) * (1 - b.e) * (a.r - b.r) := by
  sorry

/-- Theorem 3.3: minimum over all permutations. Deliberate independent challenge hole. -/
theorem sorted_minimal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => a.r ≤ b.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias xs ≤ bias ys := by
  sorry

/-- Theorem 3.3: maximum over all permutations. Deliberate independent challenge hole. -/
theorem sorted_maximal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => b.r ≤ a.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias ys ≤ bias xs := by
  sorry

/-- Theorem 4.1: probability validity. Deliberate independent challenge hole. -/
theorem triangle_simplex (truth : Triple) {s b : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {v : Triple → ℝ} (hv : Simplex v) : Simplex (triangle truth s b v) := by
  sorry

/-- Theorem 4.1: complete image. Deliberate independent challenge hole. -/
theorem image_iff_triangle (truth : Triple) (s b : ℝ) (q : Triple → ℝ) :
    Image truth s b q ↔ ∃ v, Simplex v ∧ triangle truth s b v = q := by
  sorry

/-- Theorem 4.1: inverse and membership. Deliberate independent challenge hole. -/
theorem image_iff_bounds {truth : Triple} {s b : ℝ} (hsb : 0 < s * b)
    (q : Triple → ℝ) :
    Image truth s b q ↔
      sum3 q = 1 ∧ ∀ i, base s b + (if i = truth then 1 - s else 0) ≤ q i := by
  sorry

/-- Theorem 4.2: exact margin. Deliberate independent challenge hole. -/
theorem margin_identity (truth j : Triple) (hj : j ≠ truth)
    (s b : ℝ) (w : Triple → ℝ) :
    observed truth s b w truth - observed truth s b w j =
      1 - s + s * b * (w truth - w j) := by
  sorry

/-- Theorem 4.2: uniform margin bound. Deliberate independent challenge hole. -/
theorem sharp_margin_bound {truth j : Triple} (hj : j ≠ truth)
    {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    {w : Triple → ℝ} (hw : Admissible w) :
    1 - s * (1 + b) ≤ observed truth s b w truth - observed truth s b w j := by
  sorry

/-- Theorem 4.2: sharpness. Deliberate independent challenge hole. -/
theorem sharp_margin_attained {truth j : Triple} (hj : j ≠ truth) (s b : ℝ) :
    Admissible (unit j) ∧
    observed truth s b (unit j) truth - observed truth s b (unit j) j =
      1 - s * (1 + b) := by
  sorry

/-- Theorem 4.2: sharp R* criterion. Deliberate independent challenge hole. -/
theorem uniform_robustness_iff (truth : Triple) {s b : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) :
    UniformWins truth s b ↔ s * (1 + b) < 1 := by
  sorry

/-- Theorem 4.3: two-truth ambiguity. Deliberate independent challenge hole. -/
theorem pair_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, Image 0 s b q ∧ Image 1 s b q) ↔ 1 ≤ s * (1 + b) := by
  sorry

/-- Theorem 4.3: three-truth ambiguity. Deliberate independent challenge hole. -/
theorem triple_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, ∀ truth, Image truth s b q) ↔ 2 ≤ s * (2 + b) := by
  sorry

/-- Corollary 4.4: two-truth lower bound. Deliberate independent challenge hole. -/
theorem two_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    1 / 2 ≤ 1 - decision 0 ∨ 1 / 2 ≤ 1 - decision 1 := by
  sorry

/-- Corollary 4.4: three-truth lower bound. Deliberate independent challenge hole. -/
theorem three_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    ∃ i, 2 / 3 ≤ 1 - decision i := by
  sorry

end RstarRobustnessChallenge
