module

public import InheritanceMoments.EpochDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem taylor_enclosure {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hn : 0 < n) :
    Real.exp (-x) ∈ Set.Icc
      ((∑ m ∈ Finset.range n, (-x)^m / (m.factorial : ℝ)) -
        x^n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)))
      ((∑ m ∈ Finset.range n, (-x)^m / (m.factorial : ℝ)) +
        x^n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) := by
  have h := Real.exp_bound (x := -x) (by simpa [abs_of_nonneg hx]) hn
  rw [abs_neg, abs_of_nonneg hx, abs_sub_le_iff] at h
  exact ⟨by linarith, by linarith⟩

theorem outward_enclosure {l x h d : ℝ} (hd : 0 < d) (hmem : x ∈ Set.Icc l h) :
    x ∈ Set.Icc ((⌊l*d⌋ : ℝ)/d) (-((⌊-h*d⌋ : ℝ)/d)) := by
  constructor
  · exact (div_le_iff₀ hd).mpr ((Int.floor_le _).trans
      (mul_le_mul_of_nonneg_right hmem.1 hd.le))
  · rw [le_neg, div_le_iff₀ hd]
    exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right (neg_le_neg hmem.2) hd.le)

theorem signed_enclosure {l x h : ℝ} (hmem : x ∈ Set.Icc l h) (c : ℝ) :
    c*x ∈ Set.Icc (min (c*l) (c*h)) (max (c*l) (c*h)) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hmem.1 hc),
      (mul_le_mul_of_nonneg_left hmem.2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hmem.2 hc),
      (mul_le_mul_of_nonpos_left hmem.1 hc).trans (le_max_left _ _)⟩

theorem product_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    x*y ∈ Set.Icc (a*c) (b*d) :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩

theorem double_enclosure {l x h : ℝ} (hl : 0 ≤ l) (hx : Real.exp (-x) ∈ Set.Icc l h) :
    Real.exp (-(2*x)) ∈ Set.Icc (l*l) (h*h) := by
  rw [two_mul, neg_add, Real.exp_add]
  exact product_enclosure hl hl hx hx

theorem quotient_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    x/y ∈ Set.Icc (a/d) (b/c) :=
  ⟨div_le_div₀ (ha.trans hx.1) hx.1 (hc.trans_le hy.1) hy.2,
    div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hc hy.1⟩

theorem sum_enclosure {I : Type*} [Fintype I] {l x h : I → ℝ}
    (hm : ∀ i, x i ∈ Set.Icc (l i) (h i)) :
    ∑ i, x i ∈ Set.Icc (∑ i, l i) (∑ i, h i) :=
  ⟨Finset.sum_le_sum (fun i _ => (hm i).1), Finset.sum_le_sum (fun i _ => (hm i).2)⟩

theorem variance_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hl : x^2 ≤ y) (hu : y ≤ x) :
    y - x^2 ∈ Set.Icc (max 0 (c - b^2)) (min (1/4) (d - a^2)) := by
  have hs := product_enclosure ha ha hx hx
  exact ⟨max_le (by linarith) (by nlinarith [hy.1,hs.2]),
    le_min (by nlinarith [sq_nonneg (x - 1/2)]) (by nlinarith [hy.2,hs.1])⟩

end

end InheritanceMoments
