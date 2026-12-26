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

end Probability

end SparseCompatibilityChallenge
