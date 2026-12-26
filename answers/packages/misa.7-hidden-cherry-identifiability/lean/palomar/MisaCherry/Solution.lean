import MisaCherry.Sampling
import MisaCherry.Collisions

open MisaCherry

namespace MisaCherryChallenge

/-- Paper Proposition 1. -/
theorem cherry_model :
    ∀ (k : ℕ) (r t a b : ℝ),
    mixturePower k (r + t + a) (r + t + b) (a + b) =
      response k (attenuation t) (attenuation a) (attenuation b) (attenuation r) := by
  exact MisaCherry.cherry_model

/-- Paper Proposition 1. -/
theorem profile_eval :
    ∀ (k : ℕ) (u a b z : ℝ),
    (profile k u a b).eval z = response k u a b z := by
  exact MisaCherry.profile_eval

/-- Paper Proposition 1. -/
theorem profile_degree :
    ∀ (k : ℕ) (u a b : ℝ),
    (profile k u a b).natDegree ≤ k := by
  exact MisaCherry.profile_degree

/-- Paper Proposition 1. -/
theorem profile_coefficient :
    ∀ (k : ℕ) (u a b : ℝ) {j : ℕ} (hj : j ≤ k),
    (profile k u a b).coeff j = coefficient k u a b j := by
  exact MisaCherry.profile_coefficient

/-- Paper Proposition 1. -/
theorem response_pos :
    ∀ (k : ℕ) {u a b z : ℝ} (h : Admissible u a b) (hz : 0 ≤ z),
    0 < response k u a b z := by
  exact MisaCherry.response_pos

/-- Paper Proposition 1. -/
theorem observation_eq_iff :
    ∀ {k : ℕ} (hk : 0 < k) {u a b v c d z : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d) (hz : 0 ≤ z),
    observation k u a b z = observation k v c d z ↔
      response k u a b z = response k v c d z := by
  exact MisaCherry.observation_eq_iff

/-- Paper Theorem 2. -/
theorem moment_identity :
    ∀ (u a b : ℝ),
    moment u a b 2 = (moment u a b 1) ^ 2 +
      2 * (a * b) * (moment u a b 1 * u - u ^ 2) := by
  exact MisaCherry.moment_identity

/-- Paper Theorem 2. -/
theorem moments_identify :
    ∀ {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hp : a * b = c * d)
    (h1 : moment u a b 1 = moment v c d 1)
    (h2 : moment u a b 2 = moment v c d 2),
    SameCherry u a b v c d := by
  exact MisaCherry.moments_identify

/-- Paper Theorem 2. -/
theorem profile_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (heq : profile k u a b = profile k v c d),
    SameCherry u a b v c d := by
  exact MisaCherry.profile_identifies

/-- Paper Theorem 2. -/
theorem product_inverse :
    ∀ {k : ℕ} (hk : 0 < k) {u a b : ℝ} (h : Admissible u a b),
    a * b = (Real.rpow (3 * (4 : ℝ) ^ k - 2 / coefficient k u a b 0)
      (1 / (k : ℝ)) - 1) / 3 := by
  exact MisaCherry.product_inverse

/-- Paper Theorem 2. -/
theorem stem_inverse :
    ∀ {u a b : ℝ} (h : Admissible u a b),
    u = (moment u a b 1 + Real.sqrt ((moment u a b 1) ^ 2 +
      2 * ((moment u a b 1) ^ 2 - moment u a b 2) / (a * b))) / 2 := by
  exact MisaCherry.stem_inverse

/-- Paper Theorem 2. -/
theorem pendant_inverse :
    ∀ (a b : ℝ),
    ((a + b + Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = max a b) ∧
    ((a + b - Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = min a b) := by
  exact MisaCherry.pendant_inverse

/-- Paper Lemma 3. -/
theorem translated_power_sampling :
    ∀ (n k : ℕ) (w a : Fin n → ℝ),
    (∀ i, 0 ≤ a i) → ∀ (x : Fin n → ℝ), StrictMono x →
    (∀ i, 0 < x i) → (∀ i, Chebyshev.profile w a k (x i) = 0) →
    ∀ t : ℝ, 0 < t → Chebyshev.profile w a k t = 0 := by
  exact MisaCherry.Chebyshev.sampled_zero

/-- Paper Theorem 4. -/
theorem finite_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card)
    (hobs : ∀ z ∈ Z, response k u a b z = response k v c d z),
    SameCherry u a b v c d := by
  exact MisaCherry.finite_reference_identifies

/-- Paper Theorem 4. -/
theorem observed_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hobs : ∀ z ∈ Z, observation k u a b z = observation k v c d z),
    SameCherry u a b v c d := by
  exact MisaCherry.observed_reference_identifies

/-- Paper Theorem 4. -/
theorem six_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (x : Fin 6 → ℝ) (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, response k u a b (x i) = response k v c d (x i)),
    SameCherry u a b v c d := by
  exact MisaCherry.six_reference_identifies

/-- Paper Theorem 4. -/
theorem sampling_identifies :
    ∀ {k n : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hn : min (k + 1) 6 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, observation k u a b (x i) = observation k v c d (x i)),
    SameCherry u a b v c d := by
  exact MisaCherry.sampling_identifies

/-- Paper Proposition 5. -/
theorem response_one :
    ∀ (u a b z : ℝ),
    response 1 u a b z = (2 + 6 * (u * (a + b - a * b)) * z) / (11 - 3 * (a * b)) := by
  exact MisaCherry.response_one

/-- Paper Proposition 5. -/
theorem positive_one_collision :
    Admissible (9 / 10 : ℝ) (9 / 10) (9 / 10) ∧
    Admissible (16929 / 18860 : ℝ) (19 / 20) (81 / 95) ∧
    ¬ SameCherry (9 / 10 : ℝ) (9 / 10) (9 / 10) (16929 / 18860) (19 / 20) (81 / 95) ∧
    ∀ z : ℝ, response 1 (9 / 10) (9 / 10) (9 / 10) z =
      response 1 (16929 / 18860) (19 / 20) (81 / 95) z := by
  exact MisaCherry.positive_one_collision

/-- Paper Theorem 6. -/
theorem equal_radius_collision :
    ∀ (k : ℕ) (hk : 0 < k),
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      Admissible u (19 / 20) (81 / 95) ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      response k u (19 / 20) (81 / 95) (9 / 10) =
        response k (9 / 10) (9 / 10) (9 / 10) (9 / 10) := by
  exact MisaCherry.equal_radius_collision

/-- Paper Theorem 6. -/
theorem arbitrarily_many_references :
    ∀ (k : ℕ) (hk : 0 < k) (n : ℕ),
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      (∀ i : Fin n, observation k u (19 / 20) (81 / 95) (9 / 10) =
        observation k (9 / 10) (9 / 10) (9 / 10) (9 / 10)) ∧
      branchLength (9 / 10) + branchLength u +
        branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  exact MisaCherry.arbitrarily_many_references

/-- Paper Theorem 6. -/
theorem source_region :
    ∀ {u : ℝ} (hu : 2 / 5 ≤ u),
    branchLength (9 / 10) + branchLength u +
      branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  exact MisaCherry.source_region

/-- Paper Theorem 6. -/
theorem baseline_source_region :
    4 * branchLength (9 / 10) < 1 := by
  exact MisaCherry.baseline_source_region

/-- Paper Theorem 6. -/
theorem unequal_constituent_distances :
    ∀ (r t : ℝ),
    r + t + branchLength (19 / 20) ≠ r + t + branchLength (81 / 95) := by
  exact MisaCherry.unequal_constituent_distances

end MisaCherryChallenge
