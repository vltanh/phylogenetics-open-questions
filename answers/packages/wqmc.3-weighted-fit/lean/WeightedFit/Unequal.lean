module
public import WeightedFit.Basic
@[expose] public section
namespace WeightedFit

/-- The normalized kernel is trivial when the last cherry has unequal pendants. -/
lemma cat_kernel_unequal {l d : Six} (hp : Positive l) (hne : l 4 ≠ l 5)
    (h : catSame l d) (he : d 4=d 5) : ∀ i, d i=0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h5 := h 5
  have h6 := h 6; have h7 := h 7; have h8 := h 8; have h10 := h 10
  norm_num [catI, catP] at h0 h1 h2 h5 h6 h7 h8 h10
  have hxE : d 6*(l 4-l 5)=0 := by
    rw [he] at h1
    nlinarith only [h1, h2]
  have hyE : d 7*(l 4-l 5)=0 := by
    rw [he] at h6
    nlinarith only [h6, h7]
  have hx : d 6=0 := (mul_eq_zero.mp hxE).resolve_right (sub_ne_zero.mpr hne)
  have hy : d 7=0 := (mul_eq_zero.mp hyE).resolve_right (sub_ne_zero.mpr hne)
  have hL0 : d 0+d 1+d 2+d 3=0 := by
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hp 6))
    rw [hx,hy] at h0
    nlinarith only [h0]
  have hL1 : d 0+d 1+d 2+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hp 6))
    rw [hx,hy] at h1
    nlinarith only [h1]
  have hL6 : d 0+d 2+d 3+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hp 7))
    rw [hx,hy] at h6
    nlinarith only [h6]
  have hL10 : d 1+d 2+d 3+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hp 7))
    rw [hx,hy] at h10
    nlinarith only [h10]
  have hb : d 1=d 0 := by linarith only [hL0, hL1, hL6, hL10, he]
  have hc : d 2= -3*d 0 := by linarith only [hL0, hL1, hL6, hL10, he]
  have hd : d 3=d 0 := by linarith only [hL0, hL1, hL6, hL10, he]
  have hE : d 4=d 0-d 8 := by linarith only [hL0, hL1, hL6, hL10, he]
  have hF : d 5=d 0-d 8 := by linarith only [hL0, hL1, hL6, hL10, he]
  have hzprod : (l 0+l 2+l 4+l 5+l 6+2*(l 7+l 8))*d 8=0 := by
    rw [hx,hy,hc,hE,hF] at h8
    nlinarith only [h8]
  have htot : 0 < l 0+l 2+l 4+l 5+l 6+2*(l 7+l 8) := by
    linarith [hp 0,hp 2,hp 4,hp 5,hp 6,hp 7,hp 8]
  have hz := scalar_mul_zero hzprod (ne_of_gt htot)
  have haprod : (4*(l 6+l 7+l 8))*d 0=0 := by
    rw [hx,hy,hb,hE,hF,hz] at h5
    nlinarith only [h5]
  have ha : d 0=0 := scalar_mul_zero haprod (by
    have hpos : 0 < 4*(l 6+l 7+l 8) := by linarith [hp 6,hp 7,hp 8]
    exact ne_of_gt hpos)
  intro i
  fin_cases i <;> simp_all

lemma bal_kernel_unequal {l d : Six} (hp : Positive l) (hne : l 4 ≠ l 5)
    (h : balSame l d) (he : d 4=d 5) : ∀ i, d i=0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h10 := h 10; have h14 := h 14
  norm_num [balI, balP] at h0 h1 h2 h3 h5 h6 h7 h10 h14
  have hxE : d 6*(l 4-l 5)=0 := by
    rw [he] at h1
    nlinarith only [h1, h2]
  have hyE : d 7*(l 4-l 5)=0 := by
    rw [he] at h6
    nlinarith only [h6, h7]
  have hx : d 6=0 := (mul_eq_zero.mp hxE).resolve_right (sub_ne_zero.mpr hne)
  have hy : d 7=0 := (mul_eq_zero.mp hyE).resolve_right (sub_ne_zero.mpr hne)
  have hL0 : d 0+d 1+d 2+d 3=0 := by
    apply scalar_mul_zero (a:=l 6+l 7) _ (ne_of_gt (by linarith [hp 6,hp 7]))
    rw [hx,hy] at h0
    nlinarith only [h0]
  have hL1 : d 0+d 1+d 2+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hp 6))
    rw [hx,hy] at h1
    nlinarith only [h1]
  have hL3 : d 0+d 1+d 3+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hp 6))
    rw [hx,hy] at h3
    nlinarith only [h3]
  have hL6 : d 0+d 2+d 3+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hp 7))
    rw [hx,hy] at h6
    nlinarith only [h6]
  have hL10 : d 1+d 2+d 3+d 4+d 8=0 := by
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hp 7))
    rw [hx,hy] at h10
    nlinarith only [h10]
  have hb : d 1=d 0 := by linarith only [hL0, hL1, hL3, hL6, hL10, he]
  have hc : d 2= -d 0 := by linarith only [hL0, hL1, hL3, hL6, hL10, he]
  have hd : d 3= -d 0 := by linarith only [hL0, hL1, hL3, hL6, hL10, he]
  have hE : d 4= -d 0-d 8 := by linarith only [hL0, hL1, hL3, hL6, hL10, he]
  have hF : d 5= -d 0-d 8 := by linarith only [hL0, hL1, hL3, hL6, hL10, he]
  have hzprod : (l 0+l 1+l 4+l 5+2*(l 6+l 8))*d 8=0 := by
    rw [hx,hb,hE,hF] at h5
    nlinarith only [h5]
  have htot : 0 < l 0+l 1+l 4+l 5+2*(l 6+l 8) := by
    linarith [hp 0,hp 1,hp 4,hp 5,hp 6,hp 8]
  have hz := scalar_mul_zero hzprod (ne_of_gt htot)
  have haprod : (4*(l 7+l 8))*d 0=0 := by
    rw [hy,hc,hd,hE,hF,hz] at h14
    nlinarith only [h14]
  have ha : d 0=0 := scalar_mul_zero haprod (by
    have hpos : 0 < 4*(l 7+l 8) := by linarith [hp 7,hp 8]
    exact ne_of_gt hpos)
  intro i
  fin_cases i <;> simp_all

lemma scale_positive {l m : Six} (hl : Positive l) (hm : Positive m)
    {r : ℝ} (h : ∀ i, m i=r*l i) : 0 < r := by
  by_contra! hr
  have hn := mul_nonpos_of_nonpos_of_nonneg hr (le_of_lt (hl 6))
  have he := h 6
  linarith [hm 6]

/-- Local rigidity for a caterpillar with one unequal end cherry. -/
theorem cat_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : catSame l m) : Homothetic l m := by
  let r := (m 4-m 5)/(l 4-l 5)
  let d : Six := fun i => m i-r*l i
  have he : d 4=d 5 := by
    dsimp [d,r]
    apply sub_eq_zero.mp
    field_simp [sub_ne_zero.mpr hne]
    ring
  have hz := cat_kernel_unequal hl hne (catSame_submul h r) he
  have hs : ∀ i, m i=r*l i := by
    intro i
    have hh := hz i
    change m i-r*l i=0 at hh
    linarith
  exact ⟨r,scale_positive hl hm hs,hs⟩

/-- The same normalization works for the three-cherry shape. -/
theorem bal_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : balSame l m) : Homothetic l m := by
  let r := (m 4-m 5)/(l 4-l 5)
  let d : Six := fun i => m i-r*l i
  have he : d 4=d 5 := by
    dsimp [d,r]
    apply sub_eq_zero.mp
    field_simp [sub_ne_zero.mpr hne]
    ring
  have hz := bal_kernel_unequal hl hne (balSame_submul h r) he
  have hs : ∀ i, m i=r*l i := by
    intro i
    have hh := hz i
    change m i-r*l i=0 at hh
    linarith
  exact ⟨r,scale_positive hl hm hs,hs⟩

end WeightedFit
