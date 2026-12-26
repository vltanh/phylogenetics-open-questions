import EqualEdgeFitch.Formula

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitch

lemma cubic_122_left (x : ℝ) :
    cubic 122 x = 84240*(x-793/9360)^2 + 107/80 +
      28800*x^2*(1/10-x) := by unfold cubic; ring

lemma cubic_122_right (x : ℝ) :
    cubic 122 x = 21 + 2286*(x-1/10) +
      (78480-28800*(x-1/10))*(x-1/10)^2 := by unfold cubic; ring

lemma cubic_122_positive (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < cubic 122 x := by
  by_cases hs : x ≤ 1/10
  · rw [cubic_122_left]
    have hdiff : 0 ≤ 1/10-x := by linarith
    have hlast : 0 ≤ 28800*x^2*(1/10-x) := by positivity
    nlinarith [sq_nonneg (x-793/9360)]
  · have hz : 0 ≤ x-1/10 := by linarith
    have hb : 0 ≤ 78480-28800*(x-1/10) := by linarith
    rw [cubic_122_right]
    have hp : 0 ≤ (78480-28800*(x-1/10))*(x-1/10)^2 := by positivity
    nlinarith

/-- The sharp positive range is one continuous two-parameter certificate. -/
theorem cubic_small_alphabet (r x : ℝ) (hr : 2 ≤ r) (hr122 : r ≤ 122)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 < cubic r x := by
  let t := r - 2
  let f := -2*x^3+6*x^2-x
  let g := 6*x^2+x+5
  let h := 6*x+6
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht120 : t ≤ 120 := by dsimp [t]; linarith
  have hg : 0 < g := by dsimp [g]; nlinarith [sq_nonneg x]
  have hh : 0 < h := by dsimp [h]; linarith
  have hid : cubic r x = t^2*f+t*g+h := by dsimp [t, f, g, h, cubic]; ring
  by_cases hf : 0 ≤ f
  · rw [hid]
    have htf : 0 ≤ t^2*f := by positivity
    have htg : 0 ≤ t*g := by positivity
    linarith
  · have h122 := cubic_122_positive x hx hx1
    have htwo : 0 < cubic 2 x := by unfold cubic; nlinarith
    have hinter : 120*cubic r x =
        (120-t)*cubic 2 x+t*cubic 122 x-120*t*(120-t)*f := by
      dsimp [t, f, cubic]
      ring
    have hrem : 0 ≤ -120*t*(120-t)*f := by
      have hn : 0 ≤ -f := by linarith
      have heq : -120*t*(120-t)*f = 120*t*(120-t)*(-f) := by ring
      rw [heq]
      have hleft : 0 ≤ 120-t := by linarith
      positivity
    have hleft : 0 ≤ 120-t := by linarith
    have hl : 0 ≤ (120-t)*cubic 2 x := by positivity
    have hr' : 0 ≤ t*cubic 122 x := by positivity
    by_cases ht0 : t = 0
    · have heq : r = 2 := by dsimp [t] at ht0; linarith
      simpa [heq] using htwo
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hp : 0 < t*cubic 122 x := mul_pos htpos h122
      nlinarith

theorem dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    singleLeaf r x ≤ accuracy r x := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hru : (r : ℝ) ≤ 122 := by exact_mod_cast hu
  have hh := cubic_small_alphabet r x hr2 hru hx hx1
  have he := accuracy_formula r hr x
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 ≤ (r : ℝ)-1 := by linarith
  have hxx : 0 ≤ 1-x := by linarith
  have hp : 0 ≤ ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by positivity
  linarith

theorem strict_dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    singleLeaf r x < accuracy r x := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hru : (r : ℝ) ≤ 122 := by exact_mod_cast hu
  have hh := cubic_small_alphabet r x hr2 hru (le_of_lt hx) (le_of_lt hx1)
  have he := accuracy_formula r hr x
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hxx : 0 < 1-x := by linarith
  have hp : 0 < ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by positivity
  linarith

lemma witness_polynomial_positive (r : ℝ) (hr : 123 ≤ r) :
    0 < 37*r^2 - 4576*r + 3388 := by
  have hid : 37*r^2-4576*r+3388 =
      37*(r-123)^2+4526*(r-123)+313 := by ring
  rw [hid]
  nlinarith [sq_nonneg (r-123)]

theorem uniform_counterexamples (r : ℕ) (hr : 123 ≤ r) :
    accuracy r (1/12) < singleLeaf r (1/12) := by
  have hr2 : 2 ≤ r := by omega
  have hr123 : (123 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := witness_polynomial_positive r hr123
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hd : 0 < deficit r := by unfold deficit; positivity
  have he := fixed_signal_formula r hr2
  linarith

theorem sharp_alphabet_cutoff (r : ℕ) (hr : 2 ≤ r) :
    (∃ x : ℝ, 0 < x ∧ x < 1 ∧ accuracy r x < singleLeaf r x) ↔ 123 ≤ r := by
  constructor
  · rintro ⟨x, hx, hx1, hbad⟩
    by_contra hn
    have hu : r ≤ 122 := by omega
    have hgood := dominance_through_122 r hr hu x (le_of_lt hx) (le_of_lt hx1)
    linarith
  · intro hlarge
    exact ⟨1/12, by norm_num, by norm_num, uniform_counterexamples r hlarge⟩

/-- A quantitative, nonzero large-alphabet deficit; no numerical limit is assumed. -/
theorem alphabet_limit_error (r : ℝ) (hr : 2 ≤ r) :
    0 < alphabetLimit - deficit r ∧
    alphabetLimit - deficit r ≤ 50743 / (4478976*r) := by
  have hr0 : 0 < r := by linarith
  have hn : r ≠ 0 := ne_of_gt hr0
  have hid : alphabetLimit - deficit r =
      11*(4613*r^2-7964*r+3388)/(4478976*r^3) := by
    unfold alphabetLimit deficit
    field_simp [hn]
    <;> ring
  rw [hid]
  have hp : 0 < 4613*r^2-7964*r+3388 := by
    have hi : 4613*r^2-7964*r+3388 =
        4613*(r-2)^2+10488*(r-2)+5912 := by ring
    rw [hi]
    nlinarith [sq_nonneg (r-2)]
  constructor
  · positivity
  · have hden : 0 < (4478976 : ℝ)*r^3 := by positivity
    apply (div_le_iff₀ hden).2
    have hs : (50743 / (4478976*r)) * (4478976*r^3) = 50743*r^2 := by
      field_simp [hn]
      <;> ring
    rw [hs]
    nlinarith

end EqualEdgeFitch
