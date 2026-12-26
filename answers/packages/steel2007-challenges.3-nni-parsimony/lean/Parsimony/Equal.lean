module
public import Parsimony.Vertices
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

variable {a b c d h p x y : ℝ}

theorem stable (hy : 0 < y) (ha : Triangle y a b) (hc : Triangle y c d) :
    base y < getS a b c d ∧ fixed y + slope y * (getS a b c d - base y) ≤
      getD (corr y) a b c d := by
  have fB := extend hy ha (corner_BB hy) (corner_BQ hy) (corner_BT hy)
  have fQ := extend hy ha (mirror (corner_BQ hy)) (corner_QQ hy) (corner_QT hy)
  have fT := extend hy ha (mirror (corner_BT hy)) (mirror (corner_QT hy)) (corner_TT hy).1
  have r := extend hy hc (mirror fB.1) (mirror fQ.1) (mirror fT.1)
  have t := fT.2 (corner_TT hy).2
  have u := r.2 (by unfold getS at *; linarith)
  have v := r.1.2
  unfold spare at v
  exact ⟨sub_pos.mp u, by linarith⟩

theorem pairS (p : ℝ) (t u : Fringe) : present (.fork p t u) =
    getS (present t) (delta t) (present u) (delta u) := by
  unfold delta present
  rw [fork_a]
  unfold getS amb
  ring

theorem pairD (p : ℝ) (t u : Fringe) : delta (.fork p t u) =
    getD (1-2*p) (present t) (delta t) (present u) (delta u) := by
  unfold delta present
  rw [fork_a,fork_w]
  unfold getD err amb raw
  ring

theorem triangle (hy : 0 < y) (hp : 1-2*p = corr y) {t : Fringe}
    (ht : within p p t) : Triangle y (present t) (delta t) := by
  obtain ⟨_,hs,hl,hx,hh⟩ := limits hy
  have hp₀ : 0 ≤ p := by linarith
  have hp' : p ≤ 1/2 := by linarith
  induction t with
  | tip r =>
    have e := le_antisymm ht.2 ht.1
    simp only [Triangle, delta, present, tip_a, tip_w, e, sub_zero, hp, mul_one, slope_eq hy]
    exact ⟨hs, le_rfl, by linarith⟩
  | fork r t u ih jh =>
    have upper := ceiling ht hp₀ hp'
    obtain ⟨hr,hr',ht,hu⟩ := ht
    have e := le_antisymm hr' hr
    subst r
    have z := stable hy (ih ht) (jh hu)
    refine ⟨by rw [pairS]; exact z.1,?_,by rw [pairS,pairD,hp]; exact z.2⟩
    rw [← hp]
    unfold delta
    linarith

theorem inner (hy : 0 < y) (hp : 1-2*p = corr y) {t : Fringe}
    (ht : within p p t) :
    base y < present t ∧ low y < bias t ∧ bias t ≤ corr y := by
  obtain ⟨hs,hu,hd⟩ := triangle hy hp ht
  have s := (limits hy).1.trans hs
  have q := mul_lt_mul_of_pos_right (slope_gt hy) (sub_pos.mpr hs)
  unfold fixed at hd
  refine ⟨hs, (mul_lt_mul_iff_right₀ s).mp ?_, (mul_le_mul_iff_right₀ s).mp ?_⟩
  · rw [bias_eq t s]; linarith
  · rw [bias_eq t s,mul_comm]; exact hu

theorem parameter (hx : 0 < x) (hx' : x < 1) (e : h*(4-2*x^2) = 3-x^2) :
    ∃ y, 0 < y ∧ h = corr y ∧ x = low y := by
  have he : 0 < 1-x := by linarith
  have ht : 0 < 4-2*x^2 := by nlinarith
  refine ⟨x/(1-x),by positivity,?_,?_⟩
  · apply mul_right_cancel₀ ht.ne'
    rw [e]
    unfold corr
    field_simp
    ring
  · unfold low
    field_simp
    ring

theorem solve_corr (hl : 3/4 < h) (hu : h < 1) :
    ∃ x, 0 < x ∧ x < 1 ∧ h*(4-2*x^2) = 3-x^2 := by
  have a : 0 < 2*h-1 := by linarith
  have b : 0 < (4*h-3)/(2*h-1) := div_pos (by linarith) a
  refine ⟨Real.sqrt ((4*h-3)/(2*h-1)), Real.sqrt_pos.mpr b,?_,?_⟩
  · apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    rw [div_lt_iff₀ a]
    linarith
  · rw [Real.sq_sqrt b.le]
    linear_combination -div_mul_cancel₀ (4*h-3) a.ne'

theorem region_positive (hp : Region p) (v : EdgeView) (hv : bounded v p p) :
    0 < meanGap v := by
  obtain ⟨x,hx,hx',e,he⟩ := hp
  obtain ⟨y,hy,h,ex⟩ := parameter hx hx' e
  obtain ⟨hs,_,hl,ht,hh⟩ := limits hy
  obtain ⟨hq,hq',ha,hb,hc,hd⟩ := hv
  obtain ⟨sa,la,ua⟩ := inner hy h ha
  obtain ⟨sb,lb,ub⟩ := inner hy h hb
  obtain ⟨sc,lc,uc⟩ := inner hy h hc
  obtain ⟨sd,ld,ud⟩ := inner hy h hd
  let l := min (min (bias v.a) (bias v.b)) (min (bias v.c) (bias v.d))
  have hlow : low y < l := lt_min (lt_min la lb) (lt_min lc ld)
  have ha' : l ≤ bias v.a := (min_le_left _ _).trans (min_le_left _ _)
  have hb' : l ≤ bias v.b := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : l ≤ bias v.c := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : l ≤ bias v.d := (min_le_right _ _).trans (min_le_right _ _)
  have hh' := ha'.trans_lt (ua.trans_lt hh)
  have h₀ := hl.trans hlow
  have h₁ := hl.trans ht
  have h₂ : 0 < 2*l-l^2-(corr y)^2 := by
    rw [h,ex] at he
    nlinarith [mul_pos (sub_pos.mpr hlow) (show 0 < 2-l-low y by linarith)]
  have m : 0 < minimum l (corr y) :=
    lt_min (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) (by positivity)) (mul_pos h₁ h₂)
  exact lt_of_lt_of_le (by positivity) (lower_gap (e := v) hs h₀ hh (by linarith) m.le
    ⟨sa.le,ha',ua⟩ ⟨sb.le,hb',ub⟩ ⟨sc.le,hc',uc⟩ ⟨sd.le,hd',ud⟩)

end Parsimony
