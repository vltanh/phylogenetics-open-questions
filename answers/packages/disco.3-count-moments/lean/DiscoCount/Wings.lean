module
public import DiscoCount.Defs

@[expose] public noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace DiscoCount
variable {Ω V L : Type*} [MeasurableSpace Ω]

theorem path_wing (a b c : ℝ) :
    (a+b-c)/2 + (a+c-b)/2 = a := by ring

theorem positive_pendant (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1) :
    0 < 1/2 + (a+b-c)/2 := by linarith

theorem positive_unfiltered_internal_length (x : InternalWingData)
    (ha : 0 < x.a) (hb : 0 < x.b) (hc : 0 < x.c) (hd : 0 < x.d)
    (hqv : 0 < x.qv) (hqv' : x.qv ≤ 1) (hqw : 0 < x.qw) (hqw' : x.qw ≤ 1) :
    0 < wingEdgeLength x := by
  unfold wingEdgeLength
  linarith [mul_nonneg (sub_nonneg.mpr hqv') (add_pos ha hb).le,
    mul_nonneg (sub_nonneg.mpr hqw') (add_pos hc hd).le,
    mul_pos hqv (mul_pos ha hb), mul_pos hqw (mul_pos hc hd)]

theorem exchangeable_length (a b c d u v : ℝ) (hu : u < a+b) (hv : v < c+d) :
    0 < (a+b-u+c+d-v)/2 := by linarith

theorem twin_reattachment (dij dai daj dab : ℝ)
    (hi : 3 ≤ dai) (hj : 3 ≤ daj) (hab : dab = 2) (hij : dij ≤ 7/2) :
    (dij - dai - daj + dab)/2 ≤ -1/4 := by linarith

theorem stable_optimum {ι : Type*} [Fintype ι] (w v D E : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, (w i + v i) ≤ 6)
    {ε : ℝ} (he : 0 ≤ ε) (hr : ε < 5/336)
    (h : ∀ i, |E i - D i| ≤ ε)
    (gap : 5/56 ≤ (∑ i, v i * D i) - ∑ i, w i * D i) :
    (∑ i, w i * E i) < ∑ i, v i * E i := by
  have bound : ∑ i, (v i * D i - w i * D i - (v i * E i - w i * E i)) ≤
      (∑ i, (w i + v i)) * ε := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 (hv i),
      mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 (hw i)]
  simp only [Finset.sum_sub_distrib] at bound
  linarith [mul_le_mul_of_nonneg_right hs he]

end DiscoCount
