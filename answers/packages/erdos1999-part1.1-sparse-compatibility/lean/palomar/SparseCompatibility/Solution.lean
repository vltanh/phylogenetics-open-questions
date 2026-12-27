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

theorem variable_threshold (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k r : ℕ) (good bad : Finset A) (x y u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hy : 0 ≤ y) (hgood : ∀ a ∈ good, x ≤ p a)
    (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∃ a ∈ good, count z a ≤ r) ∨ (∃ a ∈ bad, r+1 ≤ count z a)) ≤
      good.card * ((1 - (1-u)*x) ^ k / u^r) + (k.choose (r+1) : ℝ) * y^r := by
  exact SparseCompatibility.variable_threshold p hp0 hp1 k r good bad x y u hu hu' hy hgood hbad

theorem missing_second_moment (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k : ℕ) (G : Finset A) :
    (∑ a ∈ G, (1-p a)^k) ≤
    mass (iidWeight p) (fun z : Fin k → A => ∃ a ∈ G, ∀ i, z i ≠ a) *
      (1 + ∑ a ∈ G, (1-p a)^k) := by
  exact SparseCompatibility.missing_second_moment p hp0 hp1 k G

theorem competitor_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 + (u - 1)*(∑ a ∈ G, p a) + (u⁻¹ - 1)*(∑ a ∈ B, p a))^k := by
  exact SparseCompatibility.competitor_bound p hp0 hp1 G B hd k u hu hu'

theorem optimal_competitor (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (hg : (∑ a ∈ B, p a) < ∑ a ∈ G, p a) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 - (Real.sqrt (∑ a ∈ G, p a) - Real.sqrt (∑ a ∈ B, p a))^2)^k := by
  exact SparseCompatibility.optimal_competitor p hp0 hp1 G B hd k hg

theorem recovery_bound {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (G B : J → Finset A) (hd : ∀ j, Disjoint (G j) (B j))
    (k : ℕ) (hg : ∀ j, (∑ a ∈ B j, p a) < ∑ a ∈ G j, p a) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j,
      (∑ i, if z i ∈ G j then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B j then 1 else 0 : ℕ)) ≤
      ∑ j, (1 - (Real.sqrt (∑ a ∈ G j, p a) - Real.sqrt (∑ a ∈ B j, p a))^2)^k := by
  exact SparseCompatibility.recovery_bound p hp0 hp1 G B hd k hg

theorem sample_size {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (S : Finset A) (R : J → Finset A) (k : ℕ) (c δ : ℝ)
    (hc : 0 < c) (hc' : c < 1) (hd : 0 < δ)
    (hg : ∀ j, (∑ a ∈ R j \ S, p a) < ∑ a ∈ S \ R j, p a)
    (hr : ∀ j, 1 - (Real.sqrt (∑ a ∈ S \ R j, p a) -
      Real.sqrt (∑ a ∈ R j \ S, p a))^2 ≤ c)
    (hk : Real.log (Fintype.card J / δ) / (-Real.log c) ≤ k) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j, votes S z ≤ votes (R j) z) ≤ δ := by
  exact SparseCompatibility.sample_size p hp0 hp1 S R k c δ hc hc' hd hg hr hk

end Probability

end SparseCompatibilityChallenge
