import SparseCompatibility.Main
import SparseCompatibility.Certificate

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
  exact SparseCompatibility.frequency_certificate U S R c t hR hcard hne hhigh hlow

end Certificate

section Probability
variable {A : Type*} [Fintype A]

theorem finite_sample_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  exact SparseCompatibility.finite_sample_bound p hp0 hp1 l good bad x y hx1 hy hgood hbad

theorem finite_sample_bound_exp (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * Real.exp (-x * l) + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  exact SparseCompatibility.finite_sample_bound_exp p hp0 hp1 l good bad x y hx1 hy hgood hbad

theorem sparse_sample_bound (p : A → ℝ) (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (n l : ℕ) (hn : 0 < n)
    (good bad : Finset A) (hcard : good.card ≤ n) (a b : ℝ)
    (ha0 : 0 ≤ a) (han : a ≤ n) (hb : 0 ≤ b)
    (hgood : ∀ s ∈ good, a / n ≤ p s)
    (hbad : ∀ s ∈ bad, p s ≤ b / (n : ℝ) ^ 2)
    (hl : 3 * n * Real.log n ≤ (l : ℝ) * a) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 / (n : ℝ) ^ 2 + ((3 * l).choose 3 : ℝ) * (b / (n : ℝ) ^ 2) ^ 2 := by
  exact SparseCompatibility.sparse_sample_bound p hp0 hp1 n l hn good bad hcard a b ha0 han hb hgood hbad hl

end Probability

end SparseCompatibilityChallenge
