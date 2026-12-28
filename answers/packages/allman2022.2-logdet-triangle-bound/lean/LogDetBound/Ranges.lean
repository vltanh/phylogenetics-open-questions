module

public import LogDetBound.Order
public import LogDetBound.RangeDefs
public import LogDetBound.Population

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
theorem rises_trans {A B C : Mat ι} (h : rises A B) (h' : rises B C) : rises A C := by
  have h₁ : A < B := lt_of_le_of_ne (Matrix.le_iff.mpr h.1) h.2
  have h₂ : B < C := lt_of_le_of_ne (Matrix.le_iff.mpr h'.1) h'.2
  exact ⟨Matrix.le_iff.mp (h₁.trans h₂).le,(h₁.trans h₂).ne⟩

omit [Fintype ι] [DecidableEq ι] in
theorem rises_positive {A B : Mat ι} (ha : A.PosDef) (h : rises A B) : B.PosDef := by
  simpa only [add_sub_cancel] using ha.add_posSemidef h.1

theorem rises_det {A B : Mat ι} (ha : A.PosDef) (h : rises A B) : A.det < B.det := by
  obtain ⟨hl,he⟩ := determinant_order ha h.1
  exact lt_of_le_of_ne hl (fun hh => h.2 (he hh))

omit [Fintype ι] [DecidableEq ι] in
theorem blend_rises {G H J : Mat ι} (h : rises H J) {t : ℝ} (ht : 0 < t) :
    rises (blend t G H) (blend t G J) := by
  unfold rises blend
  rw [add_sub_add_right_eq_sub, ← smul_sub]
  refine ⟨h.1.smul ht.le,?_⟩
  intro he
  exact h.2 (smul_right_injective _ ht.ne' (add_right_cancel he))

omit [Fintype ι] [DecidableEq ι] in
theorem blend_between {G H : Mat ι} (h : rises G H) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    rises G (blend t G H) ∧ rises (blend t G H) H := by
  have hl := blend_rises (G := G) h ht
  have hu := blend_rises (G := H) h (sub_pos.mpr ht')
  have he (A : Mat ι) (s : ℝ) : blend s A A = A := by
    rw [blend,← add_smul,add_sub_cancel,one_smul]
  have he' : blend (1-t) H G = blend t G H := by
    rw [blend,blend,sub_sub_cancel,add_comm]
  rw [he] at hl
  rw [he',he] at hu
  exact ⟨hl,hu⟩

theorem ratio_interval {A D : Mat ι} (ha : A.PosDef) (h : rises A D) :
    0 < ratio D A ∧ ratio D A < 1 := by
  have hd := (rises_positive ha h).det_pos
  exact ⟨div_pos ha.det_pos hd,(div_lt_one hd).mpr (rises_det ha h)⟩

theorem ratio_order {A B D : Mat ι} (hd : D.PosDef) (ha : A.PosDef)
    (h : rises A B) : ratio D A < ratio D B :=
  (div_lt_div_iff_of_pos_right hd.det_pos).mpr (rises_det ha h)

theorem tree_range {G H D : Mat ι} (hg : G.PosDef) (hh : rises G H) (hd : rises H D) :
    region .tree (ratio D H) (ratio D G) (ratio D G) := by
  have h₀ := rises_positive hg hh
  have h₁ := ratio_interval h₀ hd
  have h₂ := ratio_interval hg (rises_trans hh hd)
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2,h₂.1,h₂.2,rfl,ratio_order (rises_positive h₀ hd) hg hh⟩

theorem blend_chord {G H D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hd : rises H D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ratio D (blend t G H) < t + (1-t) * ratio D G := by
  have hm := rises_positive hg (blend_between hh ht ht').1
  have hl := rises_det hm (blend_rises hd ht)
  have he : blend t G D = G + t • (D - G) := by
    rw [blend,sub_smul,one_smul,smul_sub]
    abel
  rw [he] at hl
  have hc := lt_of_lt_of_le hl (determinant_chord hg (rises_trans hh hd).1 t ht.le ht'.le)
  have hp := (rises_positive (rises_positive hg hh) hd).det_pos
  unfold ratio
  apply (div_lt_iff₀ hp).mpr
  field_simp
  linarith only [hc]

theorem balanced_range {G H J D : Mat ι} (hg : G.PosDef)
    (hh : rises G H) (hd : rises H D) (hj : rises G J) (hd' : rises J D)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    region .balanced (ratio D (blend t G H)) (ratio D (blend (1-t) G J)) (ratio D G) := by
  have hu := sub_pos.mpr ht'
  have hu' : 1 - t < 1 := by linarith
  obtain ⟨ha,hA⟩ := blend_between hh ht ht'
  obtain ⟨hb,hB⟩ := blend_between hj hu hu'
  have h₁ := ratio_interval (rises_positive hg ha) (rises_trans hA hd)
  have h₂ := ratio_interval (rises_positive hg hb) (rises_trans hB hd')
  have h₃ := ratio_interval hg (rises_trans hh hd)
  have hp := rises_positive hg (rises_trans hh hd)
  refine ⟨h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,ratio_order hp hg ha,ratio_order hp hg hb,?_⟩
  linarith only [blend_chord hg hh hd ht ht',blend_chord hg hj hd' hu hu']

theorem skew_product {G H J D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hj : rises H J) (hd : rises J D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ratio D H * ratio D (blend t G J) < ratio D (blend t G H) := by
  have hp := rises_positive hg hh
  have hD := rises_positive hp (rises_trans hj hd)
  have hB := rises_positive hg (blend_between (rises_trans hh hj) ht ht').1
  have hl := rises_det hB (blend_rises hd ht)
  have hq := determinant_blend hp hD (rises_trans hj hd).1
    (hg.posSemidef.smul (sub_nonneg.mpr ht'.le)) t ht
  have h : H.det * (blend t G J).det < D.det * (blend t G H).det :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hl hp.det_pos) hq
  have hp' := hD.det_pos
  unfold ratio
  field_simp
  linarith only [h]

theorem skew_range {G H J D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hj : rises H J) (hd : rises J D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    region .skew (ratio D (blend t G H)) (ratio D (blend t G J)) (ratio D H) := by
  obtain ⟨ha,hA⟩ := blend_between hh ht ht'
  obtain ⟨hb,hB⟩ := blend_between (rises_trans hh hj) ht ht'
  have hp := rises_positive hg ha
  have hD := rises_trans hj hd
  have h₁ := ratio_interval hp (rises_trans hA hD)
  have h₂ := ratio_interval (rises_positive hg hb) (rises_trans hB hd)
  have h₃ := ratio_interval (rises_positive hg hh) hD
  have hP := rises_positive hg (rises_trans hh hD)
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,ratio_order hP hp (blend_rises hj ht),
    ratio_order hP hp hA,skew_product hg hh hj hd ht ht'⟩

theorem triangle_range [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    region .triangle (ratio (diagonal (pathMarginal μ u)) (pathSites μ u))
      (ratio (diagonal (pathMarginal μ u)) (pathOutside μ u))
      (ratio (diagonal (pathMarginal μ u)) (pathOutside μ u)) := by
  obtain ⟨f,h,hp,hA,hB⟩ := population_law μ u ha hb
  rw [← hp,← hA,← hB]
  obtain ⟨ha',hb'⟩ := network_positive μ f h
  obtain ⟨h₁,h₂⟩ := network_determinants μ f h
  have hd := (Matrix.posDef_diagonal_iff.mpr (positive_marginal μ f h)).det_pos
  have hx := div_pos ha'.det_pos hd
  have hy := div_pos hb'.det_pos hd
  have hx' := (div_lt_one hd).mpr h₁
  have ht : ((outgroup μ f).det / (diagonal (marginal μ f)).det)^2 <
      (sisters μ f).det / (diagonal (marginal μ f)).det := by
    field_simp
    simpa only [mul_comm] using h₂
  have hy' : (outgroup μ f).det / (diagonal (marginal μ f)).det < 1 := by
    nlinarith only [ht,hx']
  exact ⟨hx,hx',hy,hy',hy,hy',rfl,ht⟩

theorem coordinate_ratio [Nonempty ι] {A : Mat ι} {p : ι → ℝ}
    (ha : A.PosDef) (hp : ∀ i, 0 < p i) :
    coordinate (Fintype.card ι) (logDet p A) = ratio (diagonal p) A := by
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold coordinate logDet ratio
  rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ hk.ne']
  exact Real.exp_log (div_pos ha.det_pos (posDef_diagonal_iff.mpr hp).det_pos)

end

end LogDetBound
