import Mathlib

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

noncomputable section

namespace MisaCherry

/-- Jukes--Cantor edge attenuation; multiplying attenuations adds path lengths. -/
noncomputable def attenuation (d : ℝ) : ℝ := Real.exp (-4 * d / 3)

/-- Positive finite cherry branches, allowing a zero length as a boundary. -/
def Admissible (u a b : ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1

def denominator (k : ℕ) (p : ℝ) : ℝ :=
  3 * (4 : ℝ) ^ k - (1 + 3 * p) ^ k

/-- Equation (4) of Balaban--Mirarab, after taking its k-th power and
clearing the common factor 4^k. This is (1 - observed distance)^k. -/
noncomputable def mixturePower (k : ℕ) (dA dB dAB : ℝ) : ℝ :=
  2 * ((1 + 3 * attenuation dA) ^ k + (1 + 3 * attenuation dB) ^ k -
    (1 + 3 * attenuation ((dA + dB + dAB) / 2)) ^ k) /
    denominator k (attenuation dAB)

/-- Response of a hidden cherry at a known attachment vertex. -/
def response (k : ℕ) (u a b z : ℝ) : ℝ :=
  2 * ((1 + 3 * u * a * z) ^ k + (1 + 3 * u * b * z) ^ k -
    (1 + 3 * u * (a * b) * z) ^ k) / denominator k (a * b)

noncomputable def observation (k : ℕ) (u a b z : ℝ) : ℝ :=
  1 - Real.rpow (response k u a b z) (1 / (k : ℝ))

noncomputable def branchLength (x : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log x

def moment (u a b : ℝ) (j : ℕ) : ℝ :=
  u ^ j * (a ^ j + b ^ j - (a * b) ^ j)

def coefficient (k : ℕ) (u a b : ℝ) (j : ℕ) : ℝ :=
  2 / denominator k (a * b) * (k.choose j : ℝ) * 3 ^ j * moment u a b j

def profile (k : ℕ) (u a b : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (coefficient k u a b j)

def SameCherry (u a b v c d : ℝ) : Prop :=
  u = v ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

namespace Chebyshev

noncomputable def profile {n : ℕ} (w a : Fin n → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ i, w i * (1 + a i * z) ^ k

end Chebyshev

end MisaCherry
-- END SHARED DEFINITIONS

open MisaCherry

namespace MisaCherryChallenge

/-- Paper Proposition 1. -/
theorem cherry_model :
    ∀ (k : ℕ) (r t a b : ℝ),
    mixturePower k (r + t + a) (r + t + b) (a + b) =
      response k (attenuation t) (attenuation a) (attenuation b) (attenuation r) := by
  sorry

/-- Paper Proposition 1. -/
theorem profile_eval :
    ∀ (k : ℕ) (u a b z : ℝ),
    (profile k u a b).eval z = response k u a b z := by
  sorry

/-- Paper Proposition 1. -/
theorem profile_degree :
    ∀ (k : ℕ) (u a b : ℝ),
    (profile k u a b).natDegree ≤ k := by
  sorry

/-- Paper Proposition 1. -/
theorem profile_coefficient :
    ∀ (k : ℕ) (u a b : ℝ) {j : ℕ} (hj : j ≤ k),
    (profile k u a b).coeff j = coefficient k u a b j := by
  sorry

/-- Paper Proposition 1. -/
theorem response_pos :
    ∀ (k : ℕ) {u a b z : ℝ} (h : Admissible u a b) (hz : 0 ≤ z),
    0 < response k u a b z := by
  sorry

/-- Paper Proposition 1. -/
theorem observation_eq_iff :
    ∀ {k : ℕ} (hk : 0 < k) {u a b v c d z : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d) (hz : 0 ≤ z),
    observation k u a b z = observation k v c d z ↔
      response k u a b z = response k v c d z := by
  sorry

/-- Paper Theorem 2. -/
theorem moment_identity :
    ∀ (u a b : ℝ),
    moment u a b 2 = (moment u a b 1) ^ 2 +
      2 * (a * b) * (moment u a b 1 * u - u ^ 2) := by
  sorry

/-- Paper Theorem 2. -/
theorem moments_identify :
    ∀ {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hp : a * b = c * d)
    (h1 : moment u a b 1 = moment v c d 1)
    (h2 : moment u a b 2 = moment v c d 2),
    SameCherry u a b v c d := by
  sorry

/-- Paper Theorem 2. -/
theorem profile_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (heq : profile k u a b = profile k v c d),
    SameCherry u a b v c d := by
  sorry

/-- Paper Theorem 2. -/
theorem product_inverse :
    ∀ {k : ℕ} (hk : 0 < k) {u a b : ℝ} (h : Admissible u a b),
    a * b = (Real.rpow (3 * (4 : ℝ) ^ k - 2 / coefficient k u a b 0)
      (1 / (k : ℝ)) - 1) / 3 := by
  sorry

/-- Paper Theorem 2. -/
theorem stem_inverse :
    ∀ {u a b : ℝ} (h : Admissible u a b),
    u = (moment u a b 1 + Real.sqrt ((moment u a b 1) ^ 2 +
      2 * ((moment u a b 1) ^ 2 - moment u a b 2) / (a * b))) / 2 := by
  sorry

/-- Paper Theorem 2. -/
theorem pendant_inverse :
    ∀ (a b : ℝ),
    ((a + b + Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = max a b) ∧
    ((a + b - Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = min a b) := by
  sorry

/-- Paper Lemma 3. -/
theorem translated_power_sampling :
    ∀ (n k : ℕ) (w a : Fin n → ℝ),
    (∀ i, 0 ≤ a i) → ∀ (x : Fin n → ℝ), StrictMono x →
    (∀ i, 0 < x i) → (∀ i, Chebyshev.profile w a k (x i) = 0) →
    ∀ t : ℝ, 0 < t → Chebyshev.profile w a k t = 0 := by
  sorry

/-- Paper Theorem 4. -/
theorem finite_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card)
    (hobs : ∀ z ∈ Z, response k u a b z = response k v c d z),
    SameCherry u a b v c d := by
  sorry

/-- Paper Theorem 4. -/
theorem observed_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hobs : ∀ z ∈ Z, observation k u a b z = observation k v c d z),
    SameCherry u a b v c d := by
  sorry

/-- Paper Theorem 4. -/
theorem six_reference_identifies :
    ∀ {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (x : Fin 6 → ℝ) (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, response k u a b (x i) = response k v c d (x i)),
    SameCherry u a b v c d := by
  sorry

/-- Paper Theorem 4. -/
theorem sampling_identifies :
    ∀ {k n : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hn : min (k + 1) 6 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, observation k u a b (x i) = observation k v c d (x i)),
    SameCherry u a b v c d := by
  sorry

/-- Paper Proposition 5. -/
theorem response_one :
    ∀ (u a b z : ℝ),
    response 1 u a b z = (2 + 6 * (u * (a + b - a * b)) * z) / (11 - 3 * (a * b)) := by
  sorry

/-- Paper Proposition 5. -/
theorem positive_one_collision :
    Admissible (9 / 10 : ℝ) (9 / 10) (9 / 10) ∧
    Admissible (16929 / 18860 : ℝ) (19 / 20) (81 / 95) ∧
    ¬ SameCherry (9 / 10 : ℝ) (9 / 10) (9 / 10) (16929 / 18860) (19 / 20) (81 / 95) ∧
    ∀ z : ℝ, response 1 (9 / 10) (9 / 10) (9 / 10) z =
      response 1 (16929 / 18860) (19 / 20) (81 / 95) z := by
  sorry

/-- Paper Theorem 6. -/
theorem equal_radius_collision :
    ∀ (k : ℕ) (hk : 0 < k),
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      Admissible u (19 / 20) (81 / 95) ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      response k u (19 / 20) (81 / 95) (9 / 10) =
        response k (9 / 10) (9 / 10) (9 / 10) (9 / 10) := by
  sorry

/-- Paper Theorem 6. -/
theorem arbitrarily_many_references :
    ∀ (k : ℕ) (hk : 0 < k) (n : ℕ),
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      (∀ i : Fin n, observation k u (19 / 20) (81 / 95) (9 / 10) =
        observation k (9 / 10) (9 / 10) (9 / 10) (9 / 10)) ∧
      branchLength (9 / 10) + branchLength u +
        branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  sorry

/-- Paper Theorem 6. -/
theorem source_region :
    ∀ {u : ℝ} (hu : 2 / 5 ≤ u),
    branchLength (9 / 10) + branchLength u +
      branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  sorry

/-- Paper Theorem 6. -/
theorem baseline_source_region :
    4 * branchLength (9 / 10) < 1 := by
  sorry

/-- Paper Theorem 6. -/
theorem unequal_constituent_distances :
    ∀ (r t : ℝ),
    r + t + branchLength (19 / 20) ≠ r + t + branchLength (81 / 95) := by
  sorry

end MisaCherryChallenge
