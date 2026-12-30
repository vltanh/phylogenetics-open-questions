module

public import OrientedBlocks.Pgf

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {b c : Parameters} {z w : ℝ}

theorem odds_pos {x : ℝ} (hx : 0 < x ∧ x < 1) : 0 < odds x :=
  div_pos hx.1 (sub_pos.mpr hx.2)

theorem odds_inj {x y : ℝ} (hx : x < 1) (hy : y < 1) (h : odds x = odds y) : x = y := by
  rw [odds,odds,div_eq_div_iff (sub_pos.mpr hx).ne' (sub_pos.mpr hy).ne'] at h
  linarith

theorem insert_range (hb : valid b) (i : Fin 2) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < insertPgf b i z ∧ insertPgf b i z ≤ 1 := by
  have hu := (hb.1 i).2.2
  have hr := pgf_range hb.2.2.1 hz
  exact ⟨add_pos_of_pos_of_nonneg (sub_pos.mpr hu.2) (mul_nonneg hu.1.le hr.1),
    by unfold insertPgf; linarith [mul_le_of_le_one_right hu.1.le hr.2]⟩

theorem length_range (hb : valid b) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    lengthKernel b z w ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a,ha,_⟩ := hb.1 0
  obtain ⟨d,hd,_⟩ := hb.1 1
  have hzw : z*w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hz.1 hw.1,(mul_le_of_le_one_right hz.1 hw.2).trans hz.2⟩
  have hp := sub_pos.mpr ha
  have hq := sub_pos.mpr hd
  have hx := pgf_range hb.2.1.1 hz
  have hy := pgf_range hb.2.1.1 hw
  have ht := pgf_range hb.2.1.1 hzw
  have h0 := insert_range hb 0 hz
  have h1 := insert_range hb 1 hw
  have mul01 {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t ∧ t ≤ 1) :
      s*t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1.le,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
  refine mul01 (mul01 ⟨?_,?_⟩ h0) h1
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hp.le hq.le)
      (mul_nonneg (mul_pos a hq).le hx.1)) (mul_nonneg (mul_pos hp d).le hy.1))
      (mul_nonneg (mul_pos a d).le ht.1)
  · linarith [mul_le_of_le_one_right (mul_pos a hq).le hx.2,
      mul_le_of_le_one_right (mul_pos hp d).le hy.2,
      mul_le_of_le_one_right (mul_pos a d).le ht.2]

/-- `lem:kernel` A known count law with positive chance of a cycle determines the cycle length law. -/
theorem recover_kernel (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (heq : sameLengthPgf count b c) : sameKernel b c := by
  intro z hz w hw
  exact (pgf_strict hc hcount).injOn (length_range hb hz hw)
    (length_range hc' hz hw) (heq z hz w hw)

theorem margin_eq (hb : valid b) (hc : valid c) (h : sameKernel b c) (i : Fin 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : margin b i z = margin c i z := by
  have fst (b : Parameters) (hb : valid b) : lengthKernel b z 1 = margin b 0 z := by
    simp only [lengthKernel,margin,insertPgf,mul_one,pgf_one hb.2.1.1,pgf_one hb.2.2.1]
    ring
  have snd (b : Parameters) (hb : valid b) : lengthKernel b 1 z = margin b 1 z := by
    simp only [lengthKernel,margin,insertPgf,one_mul,pgf_one hb.2.1.1,pgf_one hb.2.2.1]
    ring
  fin_cases i
  · exact (fst b hb).symm.trans ((h z hz 1 (by simp)).trans (fst c hc))
  · exact (snd b hb).symm.trans ((h 1 (by simp) z hz).trans (snd c hc))

private theorem ratio_algebra (a b x y t u v p q : ℝ)
    (ha : a < 1) (hb : b < 1) (hpa : 0 < a) (hpb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) :
    (((1-a)*(1-b) + a*(1-b)*x + (1-a)*b*y + a*b*t)*u*v *
      ((1-a)*(1-b)*p*q)) /
    ((((1-a)*(1-b)+a*(1-b)*x)*u*q) * (((1-a)*(1-b)+(1-a)*b*y)*p*v)) - 1 =
    odds a * odds b * (t-x*y) / ((1+odds a*x)*(1+odds b*y)) := by
  have na := sub_pos.mpr ha
  have nb := sub_pos.mpr hb
  have eq : (1-a)*(1-b) + a*(1-b)*x + (1-a)*b*y + a*b*t =
      ((1-a)*(1-b)+a*(1-b)*x) * (1+odds b*y) + a*b*(t-x*y) := by
    unfold odds
    field_simp
    ring
  have e₁ : (1-a)*(1-b)+a*(1-b)*x = (1-a)*(1-b)*(1+odds a*x) := by
    unfold odds
    field_simp
  have e₂ : (1-a)*(1-b)+(1-a)*b*y = (1-a)*(1-b)*(1+odds b*y) := by
    unfold odds
    field_simp
  rw [eq,e₁,e₂]
  have o₁ := odds_pos ⟨hpa,ha⟩
  have o₂ := odds_pos ⟨hpb,hb⟩
  field_simp
  simp only [odds]
  field_simp
  ring

/-- `lem:cancel` The cross-ratio cancels private insertions. -/
theorem cancel_insertion (b : Parameters) (hb : valid b)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    crossRatio b z w - 1 =
      odds (b.p 0) * odds (b.p 1) *
        (pgf b.deletion (z * w) - pgf b.deletion z * pgf b.deletion w) /
      ((1 + odds (b.p 0) * pgf b.deletion z) * (1 + odds (b.p 1) * pgf b.deletion w)) := by
  have h0 (i : Fin 2) : 0 < 1 - b.u i := sub_pos.mpr (hb.1 i).2.2.2
  simp only [crossRatio,lengthKernel,zero_mul,mul_zero,pgf_zero,hb.2.1.2,hb.2.2.2,add_zero]
  exact ratio_algebra _ _ _ _ _ _ _ _ _ (hb.1 0).2.1 (hb.1 1).2.1
    (hb.1 0).1 (hb.1 1).1 (pgf_range hb.2.1.1 hz).1 (pgf_range hb.2.1.1 hw).1
    (insert_range hb 0 hz).1 (insert_range hb 1 hw).1 (h0 0) (h0 1)

end OrientedBlocks
