import PairwiseInformation.Defs
import PairwiseInformation.Main
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! Concrete symmetric substitution experiments, with arbitrary alphabet size.
The branch fidelity is the probability of retaining the ancestral state in the
copy-or-uniform-resample representation of the symmetric Markov channel. -/
noncomputable section
namespace PairwiseInformation

/-- The five equality-pattern probabilities on a three-leaf symmetric star.
`k` is an alphabet size (the algebra also works for every real `k ≥ 3`). -/
def symmetricStar (k t : ℝ) : Weights where
  a := (1 + 3 * (k - 1) * t ^ 2 + (k - 1) * (k - 2) * t ^ 3) / k ^ 2
  b := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  c := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  d := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  e := (k - 1) * (k - 2) * (1 - t) ^ 2 * (1 + 2 * t) / k ^ 2

theorem symmetricStar_positive {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t)
    (ht1 : t < 1) : Positive (symmetricStar k t) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have h1t : 0 < 1 - t := by linarith
  unfold Positive symmetricStar
  dsimp
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

theorem symmetricStar_normalized {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    let p := symmetricStar k t
    p.a + p.b + p.c + p.d + p.e = 1 := by
  dsimp [symmetricStar]
  field_simp
  <;> ring

/-- Direct enumeration of the copy/resample mechanisms for the all-equal event. -/
theorem symmetricStar_all_equal {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    (symmetricStar k t).a =
      t ^ 3 + 3 * t ^ 2 * (1 - t) / k +
        (3 * t * (1 - t) ^ 2 + (1 - t) ^ 3) / k ^ 2 := by
  dsimp [symmetricStar]
  field_simp
  <;> ring

/-- For a specified odd taxon, only the two other leaves may both copy the root. -/
theorem symmetricStar_one_odd {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    (symmetricStar k t).b =
      t ^ 2 * (1 - t) * (k - 1) / k +
        (3 * t * (1 - t) ^ 2 + (1 - t) ^ 3) * (k - 1) / k ^ 2 := by
  dsimp [symmetricStar]
  field_simp
  <;> ring

theorem symmetricStar_all_different {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    (symmetricStar k t).e =
      (3 * t * (1 - t) ^ 2 + (1 - t) ^ 3) * (k - 1) * (k - 2) / k ^ 2 := by
  dsimp [symmetricStar]
  field_simp
  <;> ring

theorem symmetricStar_odds_half {k : ℝ} (hk : 3 ≤ k) :
    odds (symmetricStar k (1 / 2)) =
      16 * (k - 2) ^ 2 * (k ^ 2 + 3 * k + 4) / ((k - 1) * (k + 4) ^ 3) := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hk4 : k + 4 ≠ 0 := by linarith
  have hkpos : 0 < k := by linarith
  have hpoly : 64 + k * 48 + k ^ 2 * 12 + k ^ 3 ≠ 0 := by positivity
  unfold odds symmetricStar
  dsimp
  field_simp [hk0, hk1, hk4]
  all_goals ring_nf
  all_goals field_simp [hpoly]
  all_goals ring

theorem symmetricStar_odds_third {k : ℝ} (hk : 3 ≤ k) :
    odds (symmetricStar k (1 / 3)) =
      50 * (k - 2) ^ 2 * (k ^ 2 + 6 * k + 20) / ((k - 1) * (k + 10) ^ 3) := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hk10 : k + 10 ≠ 0 := by linarith
  have hkpos : 0 < k := by linarith
  have hpoly : 1000 + k * 300 + k ^ 2 * 30 + k ^ 3 ≠ 0 := by positivity
  unfold odds symmetricStar
  dsimp
  field_simp [hk0, hk1, hk10]
  all_goals ring_nf
  all_goals field_simp [hpoly]
  all_goals ring

/-- All alphabet sizes at least three have nonconstant conditional odds,
witnessed by two strictly positive, finite-length star models. -/
theorem symmetricStar_odds_differ {k : ℝ} (hk : 3 ≤ k) :
    odds (symmetricStar k (1 / 2)) < odds (symmetricStar k (1 / 3)) := by
  rw [symmetricStar_odds_half hk, symmetricStar_odds_third hk]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have hk4 : 0 < k + 4 := by linarith
  have hk10 : 0 < k + 10 := by linarith
  have hpoly : 0 < 17 * k ^ 3 + 186 * k ^ 2 + 348 * k - 1360 := by
    have hsq : 9 ≤ k ^ 2 := by nlinarith
    have hcube : 0 ≤ k ^ 3 := by positivity
    nlinarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hpos : 0 < 2 * k ^ 2 * (k - 2) ^ 2 * (k - 1) *
      (17 * k ^ 3 + 186 * k ^ 2 + 348 * k - 1360) := by positivity
  nlinarith only [hpos]

theorem symmetricStar_not_sufficient {k : ℝ} (hk : 3 ≤ k) (n : ℕ) (hn : 3 ≤ n) :
    ¬ RatioSufficientAt (fun t : Set.Ioo (0 : ℝ) 1 => symmetricStar k t) n := by
  intro h
  have hc := (sufficient_iff_constant_odds
    (fun t : Set.Ioo (0 : ℝ) 1 => symmetricStar k t)
    (fun t => symmetricStar_positive hk t.property.1.le t.property.2) n hn).mp h
  have he := hc ⟨1 / 2, by constructor <;> norm_num⟩
    ⟨1 / 3, by constructor <;> norm_num⟩
  exact (ne_of_lt (symmetricStar_odds_differ hk)) he

/-- The general three-edge symmetric model; b denotes the first leaf being odd. -/
def symmetricTripod (k x y z : ℝ) : Weights :=
  let a := (1 + (k - 1) * (x * y + x * z + y * z) +
    (k - 1) * (k - 2) * x * y * z) / k ^ 2
  let b := (1 + (k - 1) * y * z) / k - a
  let c := (1 + (k - 1) * x * z) / k - a
  let d := (1 + (k - 1) * x * y) / k - a
  ⟨a, b, c, d, 1 - a - b - c - d⟩

theorem symmetricTripod_on_diagonal {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    symmetricTripod k t t t = symmetricStar k t := by
  ext <;> dsimp [symmetricTripod, symmetricStar] <;> field_simp <;> ring

/-- The first-edge derivative of the five tripod probabilities. -/
def tripodDerivativeFirst (k y z : ℝ) : Weights :=
  let a := (k - 1) * (y + z + (k - 2) * y * z) / k ^ 2
  let b := -a
  let c := (k - 1) * z / k - a
  let d := (k - 1) * y / k - a
  ⟨a, b, c, d, -a - b - c - d⟩

theorem tripod_first_affine (k x y z : ℝ) :
    let p := symmetricTripod k 0 y z
    let dp := tripodDerivativeFirst k y z
    symmetricTripod k x y z =
      ⟨p.a + x * dp.a, p.b + x * dp.b, p.c + x * dp.c,
        p.d + x * dp.d, p.e + x * dp.e⟩ := by
  ext <;> dsimp [symmetricTripod, tripodDerivativeFirst] <;>
    simp only [div_eq_mul_inv] <;> ring

/-- All five entries of the claimed derivative vector are actual derivatives. -/
theorem tripod_first_hasDerivAt (k x y z : ℝ) :
    HasDerivAt (fun u => (symmetricTripod k u y z).a) (tripodDerivativeFirst k y z).a x ∧
    HasDerivAt (fun u => (symmetricTripod k u y z).b) (tripodDerivativeFirst k y z).b x ∧
    HasDerivAt (fun u => (symmetricTripod k u y z).c) (tripodDerivativeFirst k y z).c x ∧
    HasDerivAt (fun u => (symmetricTripod k u y z).d) (tripodDerivativeFirst k y z).d x ∧
    HasDerivAt (fun u => (symmetricTripod k u y z).e) (tripodDerivativeFirst k y z).e x := by
  have h (f : Weights → ℝ)
      (hf : ∀ u, f (symmetricTripod k u y z) =
        f (symmetricTripod k 0 y z) + u * f (tripodDerivativeFirst k y z)) :
      HasDerivAt (fun u => f (symmetricTripod k u y z)) (f (tripodDerivativeFirst k y z)) x := by
    have hd : HasDerivAt
        (fun u => f (symmetricTripod k 0 y z) + u * f (tripodDerivativeFirst k y z))
        (f (tripodDerivativeFirst k y z)) x := by
      simpa only [zero_add, one_mul] using
        (hasDerivAt_const x (f (symmetricTripod k 0 y z))).add
          ((hasDerivAt_id x).mul_const (f (tripodDerivativeFirst k y z)))
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  refine ⟨h Weights.a ?_, h Weights.b ?_, h Weights.c ?_, h Weights.d ?_, h Weights.e ?_⟩
  all_goals
    intro u
    exact congrArg _ (tripod_first_affine k u y z)

/-- The scalar coefficient of the missing count in any directional score. -/
def scoreContrast (p dp : Weights) : ℝ :=
  dp.a / p.a - dp.b / p.b - dp.c / p.c - dp.d / p.d + 2 * dp.e / p.e

theorem dna_interior_values :
    symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3) =
      ⟨5 / 36, 7 / 36, 7 / 36, 7 / 36, 5 / 18⟩ := by
  ext <;> norm_num [symmetricTripod]

theorem dna_interior_derivative :
    tripodDerivativeFirst 4 (1 / 3) (1 / 3) =
      ⟨1 / 6, -(1 / 6), 1 / 12, 1 / 12, -(1 / 6)⟩ := by
  ext <;> norm_num [tripodDerivativeFirst]

/-- At this interior DNA point, the first-edge score is already determined by
the pairwise totals. Symmetry gives the same conclusion for the other edges. -/
theorem dna_interior_zero_score_contrast :
    scoreContrast (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
      (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) = 0 := by
  rw [dna_interior_values, dna_interior_derivative]
  norm_num [scoreContrast]

end PairwiseInformation
