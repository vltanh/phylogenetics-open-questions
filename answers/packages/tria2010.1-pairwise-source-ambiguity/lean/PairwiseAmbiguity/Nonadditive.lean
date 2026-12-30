module

public import PairwiseAmbiguity.Overlap

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical
open Topology Filter Real

private theorem three_paths (x y z b : ℝ) (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) (hb : 0 < b ∧ b < 1) :
    multiplicative (x*y) (x*z*b) (y*z*b) := by
  have pos := mul_pos hz.1 hb.1
  have sm := (mul_lt_of_lt_one_right hz.1 hb.2).trans hz.2
  have h (u : ℝ) (hu : 0 < u ∧ u < 1) :=
    (mul_lt_of_lt_one_right hu.1 hu.2).trans hu.2
  exact ⟨by linarith [mul_lt_of_lt_one_right (mul_pos hy.1 pos) (h x hx)],
    by linarith [mul_lt_of_lt_one_right (mul_pos hx.1 pos) (h y hy)],
    by linarith [mul_lt_of_lt_one_right (mul_pos hx.1 hy.1) (h _ ⟨pos,sm⟩)]⟩

private theorem triangle_open (r : PairVector) (i j k : Fin 6)
    (h : multiplicative (r i) (r j) (r k)) :
    ∀ᶠ v in 𝓝 r, multiplicative (v i) (v j) (v k) := by
  have aux (i j k : Fin 6) (h : r i * r j < r k) :
      ∀ᶠ v in 𝓝 r, v i * v j < v k :=
    ((continuousAt_apply i r).mul (continuousAt_apply j r)).eventually_lt
      (continuousAt_apply k r) h
  exact (aux i j k h.1).and ((aux i k j h.2.1).and (aux j k i h.2.2))

private theorem corr_triangle (v : PairVector) (hv : ∀ i, 0 < v i ∧ v i < 1)
    (i j k : Fin 6) (h : multiplicative (v i) (v j) (v k)) :
    triangular (correction v i) (correction v j) (correction v k) := by
  have aux (i j k : Fin 6) (h : v i * v j < v k) :
      correction v k < correction v i + correction v j := by
    have hl := log_lt_log (mul_pos (hv i).1 (hv j).1) h
    rw [log_mul (hv i).1.ne' (hv j).1.ne'] at hl
    unfold correction
    linarith
  exact ⟨aux _ _ _ h.1,aux _ _ _ h.2.1,aux _ _ _ h.2.2⟩

/-- `thm:nonadditive` Corrected distances near the quartet obey strict triangle inequalities. -/
theorem metric_neighborhood (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      (∀ i, 0 < v i ∧ v i < 1) ∧ positiveMetric (correction v) := by
  let r := fidelity .ab_cd a b
  have ht : triangles r multiplicative := by
    simp only [r,triangles,pair0,pair1,pair2,pair3,pair4,pair5]
    exact ⟨three_paths _ _ _ _ (ha.1 0) (ha.1 1) (ha.1 2) ha.2,
      three_paths _ _ _ _ (ha.1 0) (ha.1 1) (ha.1 3) ha.2,
      by simpa only [mul_comm (a 2) (a 0),mul_comm (a 3) (a 0)] using
        three_paths _ _ _ _ (ha.1 2) (ha.1 3) (ha.1 0) ha.2,
      by simpa only [mul_comm (a 2) (a 1),mul_comm (a 3) (a 1)] using
        three_paths _ _ _ _ (ha.1 2) (ha.1 3) (ha.1 1) ha.2⟩
  have hbox : ∀ᶠ v in 𝓝 r, ∀ i, 0 < v i ∧ v i < 1 := by
    apply eventually_all.mpr
    intro i
    have h := fidelity_range .ab_cd _ _ ha i
    have c := continuousAt_apply i r
    exact (continuousAt_const.eventually_lt c h.1).and (c.eventually_lt continuousAt_const h.2)
  filter_upwards [hbox, triangle_open r _ _ _ ht.1, triangle_open r _ _ _ ht.2.1,
    triangle_open r _ _ _ ht.2.2.1,triangle_open r _ _ _ ht.2.2.2] with v hv h₁ h₂ h₃ h₄
  exact ⟨hv,fun i => neg_pos.mpr (log_neg (hv i).1 (hv i).2),
    corr_triangle v hv _ _ _ h₁,corr_triangle v hv _ _ _ h₂,
    corr_triangle v hv _ _ _ h₃,corr_triangle v hv _ _ _ h₄⟩

private theorem corr_strict (v : PairVector) (hv : ∀ i, 0 < v i ∧ v i < 1)
    (h₁ : v 2 * v 3 < v 1 * v 4) (h₂ : v 1 * v 4 < v 0 * v 5) :
    ThreeSumsDistinct (correction v) := by
  have sm (i j k l : Fin 6) (h : v i * v j < v k * v l) :
      correction v k + correction v l < correction v i + correction v j := by
    have hl := log_lt_log (mul_pos (hv i).1 (hv j).1) h
    rw [log_mul (hv i).1.ne' (hv j).1.ne', log_mul (hv k).1.ne' (hv l).1.ne'] at hl
    unfold correction
    linarith
  exact ⟨(sm _ _ _ _ h₂).ne,(sm _ _ _ _ (h₁.trans h₂)).ne,(sm _ _ _ _ h₁).ne⟩

/-- `thm:nonadditive` Every neighborhood contains a ball of genuinely nonadditive common observations. -/
theorem nonadditive_ambiguity (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ u : PairVector, ∃ ε : ℝ, 0 < ε ∧
      ∀ v : PairVector, ‖v-u‖ < ε →
        ‖v-fidelity .ab_cd a b‖ < δ ∧ positiveMetric (correction v) ∧
        ThreeSumsDistinct (correction v) ∧
        (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v) ∧
        (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = v) := by
  obtain ⟨w,e,hw,hw',he,hh⟩ := overlapping_alternatives a b ha
  refine ⟨w,hw,hw',fun δ hδ => ?_⟩
  let r := fidelity .ab_cd a b
  have eq : Image .ab_cd r := ⟨a,b,ha,rfl⟩
  obtain ⟨hs,hcross⟩ := (quartet_pair_image r).mp eq
  have hstrict := ((slack_pos r).mp hs).2.2.2.2.2
  have prod (u : PairVector) (i j : Fin 6) := (continuousAt_apply i u).mul (continuousAt_apply j u)
  have hsmall : ∀ᶠ v in 𝓝 r, ‖v-r‖ < min δ e := by
    simp_rw [← dist_eq_norm]
    exact Metric.ball_mem_nhds r (lt_min hδ he)
  have hlt : ∀ᶠ v in 𝓝 r, v 1*v 4 < v 0*v 5 :=
    (prod r 1 4).eventually_lt (prod r 0 5) hstrict
  let u (t : ℝ) (i : Fin 6) := r i + if i = 1 then t else 0
  have hc : Continuous u := by
    apply continuous_pi
    intro i
    unfold u
    split <;> fun_prop
  have hlim : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝 r) := by
    have hu : u 0 = r := by funext i; simp [u]
    exact hu ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hn := eventually_eventually_nhds.mpr
    (hsmall.and (hlt.and (metric_neighborhood a b ha)))
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu⟩ := (hpos.and (hlim.eventually hn)).exists
  have hneq : u t 2 * u t 3 < u t 1 * u t 4 := by
    have h4 : 0 < r 4 := (fidelity_range .ab_cd a b ha 4).1
    norm_num [u]
    linarith [mul_pos ht h4]
  have h₁ : ∀ᶠ v in 𝓝 (u t), v 2*v 3 < v 1*v 4 :=
    (prod (u t) 2 3).eventually_lt (prod (u t) 1 4) hneq
  obtain ⟨ε,hε,hh'⟩ := Metric.eventually_nhds_iff.mp (hu.and h₁)
  refine ⟨u t,ε,hε,fun v hv => ?_⟩
  obtain ⟨⟨h,hlt,hv',hmetric⟩,h₂⟩ := hh' (y := v) (by rwa [dist_eq_norm])
  exact ⟨(lt_min_iff.mp h).1,hmetric,corr_strict v hv' h₂ hlt,hh v (lt_min_iff.mp h).2⟩

end PairwiseAmbiguity
