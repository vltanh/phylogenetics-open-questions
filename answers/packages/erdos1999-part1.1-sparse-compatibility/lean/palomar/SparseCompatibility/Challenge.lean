import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace SparseCompatibility

open scoped BigOperators

noncomputable def mass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if P ω then w ω else 0

noncomputable def iidWeight {I A : Type*} [Fintype I]
    (p : A → ℝ) (z : I → A) : ℝ := ∏ i, p (z i)

noncomputable def occurrences {I A : Type*} [Fintype I]
    (z : I → A) (a : A) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => z i = a)

noncomputable def count {I A : Type*} [Fintype I]
    (z : I → A) (a : A) : ℕ := (occurrences z a).card

def separated {I A : Type*} [Fintype I]
    (z : I → A) (good bad : Finset A) : Prop :=
  (∀ a ∈ good, 3 ≤ count z a) ∧ (∀ a ∈ bad, count z a < 3)

noncomputable def block (l : ℕ) (b : Fin 3) : Finset (Fin 3 × Fin l) := by
  classical
  exact Finset.univ.image (fun j : Fin l => (b, j))

def missing {A : Type*} (l : ℕ) (good : Finset A)
    (z : Fin 3 × Fin l → A) : Prop :=
  ∃ a ∈ good, ∃ b : Fin 3, ∀ j : Fin l, z (b, j) ≠ a

def repeated {I A : Type*} [Fintype I] (bad : Finset A)
    (z : I → A) : Prop :=
  ∃ S ∈ (Finset.univ : Finset I).powersetCard 3,
    ∃ a ∈ bad, ∀ i ∈ S, z i = a

/-- Contribution of a proposed split set to a sample's compatibility score. -/
def votes {A : Type*} [DecidableEq A] {k : ℕ} (S : Finset A) (z : Fin k → A) : ℕ :=
  ∑ i, if z i ∈ S then 1 else 0

end SparseCompatibility
-- END SHARED DEFINITIONS

namespace SparseCompatibilityChallenge

open SparseCompatibility
open scoped BigOperators

section Certificate
variable {A : Type*} [DecidableEq A]

theorem frequency_certificate (U S R : Finset A) (c : A → ℕ) (t : ℕ)
    (hR : R ⊆ U) (hcard : R.card = S.card) (hne : R ≠ S)
    (hhigh : ∀ a ∈ S, t ≤ c a)
    (hlow : ∀ a ∈ U \ S, c a < t) :
    (∑ a ∈ R, c a) < ∑ a ∈ S, c a := by
  sorry

end Certificate

section Probability
variable {A : Type*} [Fintype A]

theorem finite_sample_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  sorry

theorem finite_sample_bound_exp (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * Real.exp (-x * l) + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  sorry

theorem sparse_sample_bound (p : A → ℝ) (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (n l : ℕ) (hn : 0 < n)
    (good bad : Finset A) (hcard : good.card ≤ n) (a b : ℝ)
    (ha0 : 0 ≤ a) (han : a ≤ n) (hb : 0 ≤ b)
    (hgood : ∀ s ∈ good, a / n ≤ p s)
    (hbad : ∀ s ∈ bad, p s ≤ b / (n : ℝ) ^ 2)
    (hl : 3 * n * Real.log n ≤ (l : ℝ) * a) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 / (n : ℝ) ^ 2 + ((3 * l).choose 3 : ℝ) * (b / (n : ℝ) ^ 2) ^ 2 := by
  sorry

theorem variable_threshold (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k r : ℕ) (good bad : Finset A) (x y u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hy : 0 ≤ y) (hgood : ∀ a ∈ good, x ≤ p a)
    (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∃ a ∈ good, count z a ≤ r) ∨ (∃ a ∈ bad, r+1 ≤ count z a)) ≤
      good.card * ((1 - (1-u)*x) ^ k / u^r) + (k.choose (r+1) : ℝ) * y^r := by
  sorry

theorem missing_second_moment (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k : ℕ) (G : Finset A) :
    (∑ a ∈ G, (1-p a)^k) ≤
    mass (iidWeight p) (fun z : Fin k → A => ∃ a ∈ G, ∀ i, z i ≠ a) *
      (1 + ∑ a ∈ G, (1-p a)^k) := by
  sorry

theorem competitor_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 + (u - 1)*(∑ a ∈ G, p a) + (u⁻¹ - 1)*(∑ a ∈ B, p a))^k := by
  sorry

theorem optimal_competitor (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (hg : (∑ a ∈ B, p a) < ∑ a ∈ G, p a) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 - (Real.sqrt (∑ a ∈ G, p a) - Real.sqrt (∑ a ∈ B, p a))^2)^k := by
  sorry

theorem recovery_bound {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (G B : J → Finset A) (hd : ∀ j, Disjoint (G j) (B j))
    (k : ℕ) (hg : ∀ j, (∑ a ∈ B j, p a) < ∑ a ∈ G j, p a) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j,
      (∑ i, if z i ∈ G j then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B j then 1 else 0 : ℕ)) ≤
      ∑ j, (1 - (Real.sqrt (∑ a ∈ G j, p a) - Real.sqrt (∑ a ∈ B j, p a))^2)^k := by
  sorry

theorem sample_size {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (S : Finset A) (R : J → Finset A) (k : ℕ) (c δ : ℝ)
    (hc : 0 < c) (hc' : c < 1) (hd : 0 < δ)
    (hg : ∀ j, (∑ a ∈ R j \ S, p a) < ∑ a ∈ S \ R j, p a)
    (hr : ∀ j, 1 - (Real.sqrt (∑ a ∈ S \ R j, p a) -
      Real.sqrt (∑ a ∈ R j \ S, p a))^2 ≤ c)
    (hk : Real.log (Fintype.card J / δ) / (-Real.log c) ≤ k) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j, votes S z ≤ votes (R j) z) ≤ δ := by
  sorry

end Probability

end SparseCompatibilityChallenge
