import EuclideanRepulsion.Main

set_option autoImplicit false

namespace EuclideanRepulsion

theorem uniform_gap (x y z D a b v w : ℝ) (ha : 0 ≤ a) (hab : b ≤ a)
    (hv : 0 ≤ v) (hD : D < 1) (hroot : cubic D v = x)
    (hw : w = (y+z)/2) (hresolved : w < v) (hxy : y < x) :
    uniformLoss x y z D v w + gap D x y v w ≤ uniformLoss y x z D a b := by
  let k := 2*(1-D)
  have hk : 0 < k := by dsimp [k]; linarith
  have hbase := uniform_identity x y z D a b v w hroot hw
  have hswitch := switch_identity x y z D a b
  have hcoeff : 0 ≤ a^2+2*a*v+3*v^2 :=
    by nlinarith [sq_nonneg a, sq_nonneg v, mul_nonneg ha hv]
  have hrest : 0 ≤ (a-v)^2*(a^2+2*a*v+3*v^2) :=
    mul_nonneg (sq_nonneg (a-v)) hcoeff
  have hq : uniformLoss y x z D a b - uniformLoss x y z D v w ≥
      k*(a-v)^2+4*(b-w)^2+4*(a-b)*(x-y) := by
    dsimp [k]
    nlinarith
  have hlin : 0 ≤ 4*(a-b)*(x-y) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (sub_pos.mpr hxy).le
  by_cases hfar : (v-w)/2 ≤ a-b
  · have hgain : 2*(x-y)*(v-w) ≤ 4*(a-b)*(x-y) := by
      nlinarith [mul_nonneg (sub_pos.mpr hxy).le (show 0 ≤ 2*(a-b)-(v-w) by linarith)]
    have hg : gap D x y v w ≤ 2*(x-y)*(v-w) := min_le_left _ _
    nlinarith [mul_nonneg hk.le (sq_nonneg (a-v)), sq_nonneg (b-w)]
  · have hclose : a-b < (v-w)/2 := lt_of_not_ge hfar
    have hd : (v-w)^2/4 ≤ ((a-v)-(b-w))^2 := by
      have hp := mul_nonneg
        (show 0 ≤ -((a-v)-(b-w))-(v-w)/2 by linarith)
        (show 0 ≤ -((a-v)-(b-w))+(v-w)/2 by linarith)
      nlinarith
    have hCS : 4*k*((a-v)-(b-w))^2 ≤
        (k+4)*(k*(a-v)^2+4*(b-w)^2) := by
      nlinarith [sq_nonneg (k*(a-v)+4*(b-w))]
    have hQ : k*(v-w)^2/(k+4) ≤ k*(a-v)^2+4*(b-w)^2 := by
      apply (div_le_iff₀ (by linarith : 0 < k+4)).mpr
      nlinarith [mul_nonneg hk.le (show 0 ≤ 4*((a-v)-(b-w))^2-(v-w)^2 by linarith)]
    have hg : gap D x y v w ≤ k*(v-w)^2/(k+4) := by
      exact min_le_right _ _
    linarith

theorem global_gap (x y z D v w τ : ℝ) (hv : 0 ≤ v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) (hresolved : w < v)
    (hxy : y < x) (hτx : τ ≤ x^2/2) (hτy : τ ≤ y^2/2)
    (hτz : τ ≤ z^2/2) (t : Edges) (ht : Legal t) :
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss y x z D t := by
  by_cases hl : τ ≤ loss y x z D t
  · exact (min_le_left _ _).trans hl
  · have hlt : loss y x z D t < τ := lt_of_not_ge hl
    rcases uniform_reduction y x z D t ht (hlt.trans_le hτy)
        (hlt.trans_le hτx) (hlt.trans_le hτz) with ⟨a,b,ha,ha1,hb,hab,hred⟩
    have hg := uniform_gap x y z D a b v w ha hab hv hD hroot hw hresolved hxy
    exact (min_le_right _ _).trans (hg.trans hred)

theorem gap_pos (D x y v w : ℝ) (hD : D < 1) (hxy : y < x) (hwv : w < v) :
    0 < gap D x y v w := by
  apply lt_min
  · exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxy)) (sub_pos.mpr hwv)
  · exact div_pos
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hD)) (sq_pos_of_pos (sub_pos.mpr hwv)))
      (by linarith)

theorem gap_mono_rival (D x y z v w : ℝ) (hzy : z ≤ y) (hwv : w ≤ v) :
    gap D x y v w ≤ gap D x z v w := by
  apply min_le_min
  · nlinarith [mul_nonneg (sub_nonneg.mpr hzy) (sub_nonneg.mpr hwv)]
  · exact le_rfl

theorem global_gap_both (x y z D v w τ : ℝ) (hv : 0 ≤ v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) (hresolved : w < v)
    (hxy : y < x) (hzy : z ≤ y) (hτx : τ ≤ x^2/2)
    (hτy : τ ≤ y^2/2) (hτz : τ ≤ z^2/2) (t : Edges) (ht : Legal t) :
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss y x z D t ∧
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss z x y D t := by
  constructor
  · exact global_gap x y z D v w τ hv hD hroot hw hresolved hxy hτx hτy hτz t ht
  · have hw' : w = (z+y)/2 := by rw [hw]; ring
    have hg := global_gap x z y D v w τ hv hD hroot hw' hresolved
      (hzy.trans_lt hxy) hτx hτz hτy t ht
    have heq : uniformLoss x z y D v w = uniformLoss x y z D v w := by
      dsimp [uniformLoss]
      ring
    rw [heq] at hg
    have hmono := gap_mono_rival D x y z v w hzy hresolved.le
    exact (min_le_min le_rfl (add_le_add_left hmono _)).trans hg

theorem rational_gap_bounds :
    uniformLoss (B (4/5) (2/5) (124587/128000)) (A (4/5) (2/5))
      (C (4/5) (2/5) (124587/128000)) ((A (4/5) (2/5))^2)
      (3/8) (252587/800000) = (2489475577/1280000000000 : ℝ) ∧
    gap ((A (4/5) (2/5))^2) (B (4/5) (2/5) (124587/128000))
      (A (4/5) (2/5)) (3/8) (252587/800000) =
      (1261123831209/1159040000000000 : ℝ) ∧
    (2489475577/1280000000000 : ℝ) +
      1261123831209/1159040000000000 < (C (4/5) (2/5) (124587/128000))^2/2 ∧
    (2489475577/1280000000000 : ℝ) < (9/200)^2 ∧
    (11/200 : ℝ)^2 < 2489475577/1280000000000 +
      1261123831209/1159040000000000 := by
  norm_num [A, B, C, uniformLoss, gap, min_def]

theorem metric_stability {X : Type*} [MetricSpace X]
    (p p' fit alt : X) (a b ε : ℝ)
    (hfit : dist p fit ≤ a) (halt : b ≤ dist p alt)
    (hnoise : dist p p' ≤ ε) (hmargin : a+2*ε < b) :
    dist p' fit < dist p' alt := by
  have h₁ := dist_triangle p' p fit
  have h₂ := dist_triangle p p' alt
  rw [dist_comm p' p] at h₁
  linarith

end EuclideanRepulsion
