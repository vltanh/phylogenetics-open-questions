import LocalHitOdds.Defs

set_option autoImplicit false

namespace LocalHitOddsChallenge

open LocalHitOdds

open scoped BigOperators

/-- The geometric length and residue law is a normalized independent null. -/
theorem null_normalized {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    HasSum (fun xy : List A × List B => nullMass s xy.1 xy.2) 1 := by
  sorry

/-- Theorem 1, single-core exact cutoff. -/
theorem single_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    Summable (markedMass s false) ↔ FiniteCore s := by
  sorry

/-- Theorem 1, single-core exact common normalizer. -/
theorem single_normalizer {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) :
    HasSum (markedMass s false) (1 + hitMass s) := by
  sorry

/-- Theorem 1, the exact marginal mass for each specified number of cores. -/
theorem count_mass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (k : ℕ) :
    HasSum (fun a : Outcome A B =>
      if a.2.length = k then markedMass s true a else 0) ((hitMass s)^k) := by
  sorry

/-- Theorem 1, unrestricted core-count normalizability and cutoff. -/
theorem multiple_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    Summable (markedMass s true) ↔ (FiniteCore s ∧ hitMass s < 1) := by
  sorry

/-- Theorem 1, geometric normalizer over all marked configurations. -/
theorem multiple_normalizer {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (hcount : hitMass s < 1) :
    HasSum (markedMass s true) (1 / (1 - hitMass s)) := by
  sorry

/-- Theorem 1, the product generator has the same individual path masses. -/
theorem generator_path_ratio {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (multi : Bool)
    (hm : multi = true → hitMass s < 1) (a : Outcome A B) :
    generatorMass s multi a =
      markedMass s multi a * (if multi then 1 - hitMass s else (1 + hitMass s)⁻¹) := by
  sorry

/-- Corollary 2, threshold for a common shift of the substitution scores. -/
theorem shift_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (u c : ℝ) (hu : 1 < u)
    (hx : s.alpha * s.extX < 1) (hy : s.eta * s.extY < 1) (multi : Bool) :
    Summable (markedMass (shift s u c) multi) ↔
      Real.log (matchMass s * (gapFactor s + if multi then s.theta * spacerMass s else 0)) /
        Real.log u < c := by
  sorry

/-- Theorem 3, exact finite target normalization for a given query. -/
theorem finite_target {A B : Type*} [Fintype B] (s : Parameters A B) (multi : Bool)
    (m n : ℕ) (x : Fin m → A) (hq : (∑ b, s.q b) = 1) :
    (∑ y : Fin n → B, lettersMass s.q y * finiteScore s multi (observed s x y) m n) =
      finiteScore s multi (queryAverage s x) m n := by
  sorry

/-- Theorem 3, exact finite normalization when both words have prescribed lengths. -/
theorem finite_both {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) (multi : Bool)
    (m n : ℕ) (hp : (∑ a, s.p a) = 1) (hq : (∑ b, s.q b) = 1) :
    (∑ x : Fin m → A, ∑ y : Fin n → B,
      lettersMass s.p x * lettersMass s.q y * finiteScore s multi (observed s x y) m n) =
      finiteScore s multi (averageMatch s) m n := by
  sorry

end LocalHitOddsChallenge
