import RstarRobustness.Main

noncomputable section

namespace RstarRobustnessChallenge
open RstarRobustness

/-- Lemma 2.1: transient contrast. -/
theorem generator_contrast (d c m : ℝ) (x : Mass) (i j : Triple) :
    pairRate d c m x i - pairRate d c m x j =
      -(decayRate d c m) * (x.pair i - x.pair j) := by
  exact RstarRobustness.generator_contrast d c m x i j

/-- Lemma 2.1: absorption contrast. -/
theorem absorption_contrast (c : ℝ) (x : Mass) (i j : Triple) :
    absorptionRate c x i - absorptionRate c x j = c * (x.pair i - x.pair j) := by
  exact RstarRobustness.absorption_contrast c x i j

/-- Lemma 2.1: mass conservation. -/
theorem mass_conservation (d c m : ℝ) (x : Mass) :
    togetherRate d c m x + sum3 (pairRate d c m x) + apartRate d c m x +
      sum3 (absorptionRate c x) = 0 := by
  exact RstarRobustness.mass_conservation d c m x

/-- Theorem 2.2: homogeneous epoch. -/
theorem epoch_contrast {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (i j : Triple) (t : ℝ) :
    (x t).pair i - (x t).pair j =
        attenuation d c m t * ((x 0).pair i - (x 0).pair j) ∧
    (z t i - z t j) - (z 0 i - z 0 j) =
        epochBias d c m t * ((x 0).pair i - (x 0).pair j) := by
  exact RstarRobustness.epoch_contrast h hk i j t

/-- Corollary 2.3: terminal topology law. -/
theorem homogeneous_law {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (hz : ∀ i, z 0 i = 0) (t : ℝ) :
    finished (z t) = ancestral (epochBias d c m t) (x 0).pair := by
  exact RstarRobustness.homogeneous_law h hk hz t

/-- Lemma 3.1: admissible coefficients. -/
theorem physical_epoch_valid {d c m t : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hk : 0 < decayRate d c m) :
    Valid (epoch d c m t) := by
  exact RstarRobustness.physical_epoch_valid hd hc hm ht hk

/-- Theorem 3.2: finite epoch composition. -/
theorem evolve_formula (xs : List Epoch) (u v : ℝ) :
    evolve xs (u, v) = (atten xs * u, v + bias xs * u) := by
  exact RstarRobustness.evolve_formula xs u v

/-- Theorem 3.2: concatenation. -/
theorem bias_append (xs ys : List Epoch) :
    bias (xs ++ ys) = bias xs + atten xs * bias ys := by
  exact RstarRobustness.bias_append xs ys

/-- Theorem 3.2: bias lies in [0,1]. -/
theorem bias_bounds {xs : List Epoch} (h : ∀ a ∈ xs, Valid a) :
    0 ≤ bias xs ∧ bias xs ≤ 1 := by
  exact RstarRobustness.bias_bounds h

/-- Theorem 3.3: exact adjacent exchange. -/
theorem epoch_swap (pre post : List Epoch) (a b : Epoch) :
    bias (pre ++ a :: b :: post) - bias (pre ++ b :: a :: post) =
      atten pre * (1 - a.e) * (1 - b.e) * (a.r - b.r) := by
  exact RstarRobustness.epoch_swap pre post a b

/-- Theorem 3.3: minimum over all permutations. -/
theorem sorted_minimal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => a.r ≤ b.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias xs ≤ bias ys := by
  exact RstarRobustness.sorted_minimal

/-- Theorem 3.3: maximum over all permutations. -/
theorem sorted_maximal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => b.r ≤ a.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias ys ≤ bias xs := by
  exact RstarRobustness.sorted_maximal

/-- Theorem 4.1: probability validity. -/
theorem triangle_simplex (truth : Triple) {s b : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {v : Triple → ℝ} (hv : Simplex v) : Simplex (triangle truth s b v) := by
  exact RstarRobustness.triangle_simplex truth hs0 hs1 hb0 hb1 hv

/-- Theorem 4.1: complete image. -/
theorem image_iff_triangle (truth : Triple) (s b : ℝ) (q : Triple → ℝ) :
    Image truth s b q ↔ ∃ v, Simplex v ∧ triangle truth s b v = q := by
  exact RstarRobustness.image_iff_triangle truth s b q

/-- Theorem 4.1: inverse and membership. -/
theorem image_iff_bounds {truth : Triple} {s b : ℝ} (hsb : 0 < s * b)
    (q : Triple → ℝ) :
    Image truth s b q ↔
      sum3 q = 1 ∧ ∀ i, base s b + (if i = truth then 1 - s else 0) ≤ q i := by
  exact RstarRobustness.image_iff_bounds hsb q

/-- Theorem 4.2: exact margin. -/
theorem margin_identity (truth j : Triple) (hj : j ≠ truth)
    (s b : ℝ) (w : Triple → ℝ) :
    observed truth s b w truth - observed truth s b w j =
      1 - s + s * b * (w truth - w j) := by
  exact RstarRobustness.margin_identity truth j hj s b w

/-- Theorem 4.2: uniform margin bound. -/
theorem sharp_margin_bound {truth j : Triple} (hj : j ≠ truth)
    {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    {w : Triple → ℝ} (hw : Admissible w) :
    1 - s * (1 + b) ≤ observed truth s b w truth - observed truth s b w j := by
  exact RstarRobustness.sharp_margin_bound hj hs hb hw

/-- Theorem 4.2: sharpness. -/
theorem sharp_margin_attained {truth j : Triple} (hj : j ≠ truth) (s b : ℝ) :
    Admissible (unit j) ∧
    observed truth s b (unit j) truth - observed truth s b (unit j) j =
      1 - s * (1 + b) := by
  exact RstarRobustness.sharp_margin_attained hj s b

/-- Theorem 4.2: sharp R* criterion. -/
theorem uniform_robustness_iff (truth : Triple) {s b : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) :
    UniformWins truth s b ↔ s * (1 + b) < 1 := by
  exact RstarRobustness.uniform_robustness_iff truth hs hb

/-- Theorem 4.3: two-truth ambiguity. -/
theorem pair_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, Image 0 s b q ∧ Image 1 s b q) ↔ 1 ≤ s * (1 + b) := by
  exact RstarRobustness.pair_image_intersection hs0 hs1 hb0

/-- Theorem 4.3: three-truth ambiguity. -/
theorem triple_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, ∀ truth, Image truth s b q) ↔ 2 ≤ s * (2 + b) := by
  exact RstarRobustness.triple_image_intersection hs0 hs1 hb0

/-- Corollary 4.4: two-truth lower bound. -/
theorem two_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    1 / 2 ≤ 1 - decision 0 ∨ 1 / 2 ≤ 1 - decision 1 := by
  exact RstarRobustness.two_truth_error_bound hd

/-- Corollary 4.4: three-truth lower bound. -/
theorem three_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    ∃ i, 2 / 3 ≤ 1 - decision i := by
  exact RstarRobustness.three_truth_error_bound hd

end RstarRobustnessChallenge
