module

public import RootBlobImage.StepDefs
public import RootBlobImage.Semidirected

@[expose] public section
namespace RootBlobImage

private theorem diag_pos {a : Channel} (h : NonidentityKernel a) : 0 < p0 a := by
  unfold p0
  linarith [h.x,h.y,h.z]

private theorem step_product {a b : Channel} (h : NonidentityKernel a) (k : NonidentityKernel b) : NonidentityKernel (mul a b) := by
  have ha := diag_pos h
  have hb := diag_pos k
  have j₁ : p0 a * p1 b ≤ p1 (mul a b) := by
    rw [mul_p1]
    linarith [mul_nonneg h.b hb.le,mul_nonneg h.c k.d,mul_nonneg h.d k.c]
  have j₂ : p0 a * p2 b ≤ p2 (mul a b) := by
    rw [mul_p2]
    linarith [mul_nonneg h.c hb.le,mul_nonneg h.b k.d,mul_nonneg h.d k.b]
  have j₃ : p0 a * p3 b ≤ p3 (mul a b) := by
    rw [mul_p3]
    linarith [mul_nonneg h.d hb.le,mul_nonneg h.b k.c,mul_nonneg h.c k.b]
  exact ⟨mul_pos h.x k.x,mul_pos h.y k.y,mul_pos h.z k.z,
    le_trans (mul_nonneg ha.le k.b) j₁,le_trans (mul_nonneg ha.le k.c) j₂,
    le_trans (mul_nonneg ha.le k.d) j₃,by linarith [mul_pos ha k.off]⟩

private theorem step_blend {w : ℝ} {a b : Channel} (hw : 0 < w) (hu : w < 1)
    (h : NonidentityKernel a) (k : NonidentityKernel b) : NonidentityKernel (blend w a b) := by
  have he := sub_pos.mpr hu
  have pos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < w*x + (1-w)*y :=
    fun h₁ h₂ => add_pos (mul_pos hw h₁) (mul_pos he h₂)
  have nn : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ w*x + (1-w)*y :=
    fun h₁ h₂ => add_nonneg (mul_nonneg hw.le h₁) (mul_nonneg he.le h₂)
  refine ⟨pos h.x k.x,pos h.y k.y,pos h.z k.z,?_,?_,?_,?_⟩
  · rw [blend_p1]; exact nn h.b k.b
  · rw [blend_p2]; exact nn h.c k.c
  · rw [blend_p3]; exact nn h.d k.d
  · rw [blend_p1,blend_p2,blend_p3]
    linarith [pos h.off k.off]

theorem step_obstruction (a b : Channel) (h : NonidentityKernel a) (k : NonidentityKernel b) : mul a b ≠ boundary := by
  intro he
  have ha := diag_pos h
  have hb := diag_pos k
  have hh : p2 (mul a b) = 0 := he ▸ boundary_zero
  rw [mul_p2] at hh
  have a₂ := mul_nonneg h.c hb.le
  have b₂ := mul_nonneg ha.le k.c
  have ac := mul_nonneg h.b k.d
  have bd := mul_nonneg h.d k.b
  have e : p2 a = 0 := (mul_eq_zero.mp (show p2 a * p0 b = 0 by linarith)).resolve_right hb.ne'
  have f : p2 b = 0 := (mul_eq_zero.mp (show p0 a * p2 b = 0 by linarith)).resolve_left ha.ne'
  have u := mul_eq_zero.mp (show p1 a * p3 b = 0 by linarith)
  have v := mul_eq_zero.mp (show p3 a * p1 b = 0 by linarith)
  have l := h.off
  have r := k.off
  have j₁ : p1 (mul a b) = 1/5 := by rw [he]; norm_num [boundary,p1]
  have j₃ : p3 (mul a b) = 1/5 := by rw [he]; norm_num [boundary,p3]
  rw [mul_p1,e,f] at j₁
  rw [mul_p3,e,f] at j₃
  rcases u with u|u <;> rcases v with v|v <;> simp [u,v] at j₁ j₃ <;> linarith

theorem step_factor (n : Blob) (h : StepBlob n) :
    ∃ b, NonidentityKernel b ∧ effective n = mul n.outL b := by
  obtain ⟨_,r,m,u,v,c,d,p,p',q,q'⟩ := h
  refine ⟨_,step_product r (step_blend p p'
    (step_blend q q' (step_product u c) (step_product (step_product u m) d))
    (step_blend q q' (step_product (step_product v m) c) (step_product v d))),?_⟩
  apply Channel.ext <;> dsimp [effective,pathUU,pathUV,pathVU,pathVV,mul,blend] <;> ring

private theorem step_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : NonidentityKernel E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  apply Channel.ext
  · apply scalar_internal_unique ha.x_pos hb.x_pos hc.x_pos hd.x_pos he.x_pos hE.x
    · simpa [quartet,xor,eval] using h .C .C .A .A
    · simpa [quartet,xor,eval] using h .A .A .C .C
    · simpa [quartet,xor,eval] using h .C .A .C .A
    · simpa [quartet,xor,eval] using h .A .C .A .C
  · apply scalar_internal_unique ha.y_pos hb.y_pos hc.y_pos hd.y_pos he.y_pos hE.y
    · simpa [quartet,xor,eval] using h .G .G .A .A
    · simpa [quartet,xor,eval] using h .A .A .G .G
    · simpa [quartet,xor,eval] using h .G .A .G .A
    · simpa [quartet,xor,eval] using h .A .G .A .G
  · apply scalar_internal_unique ha.z_pos hb.z_pos hc.z_pos hd.z_pos he.z_pos hE.z
    · simpa [quartet,xor,eval] using h .T .T .A .A
    · simpa [quartet,xor,eval] using h .A .A .T .T
    · simpa [quartet,xor,eval] using h .T .A .T .A
    · simpa [quartet,xor,eval] using h .A .T .A .T

theorem step_quartet_exclusion (a b c d : Channel)
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, StepBlob n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  rintro ⟨A,B,C,D,n,hn,h⟩
  obtain ⟨r,hr,he⟩ := step_factor n hn
  have hs : NonidentityKernel (effective n) := by rw [he]; exact step_product hn.1 hr
  have hx : boundary = effective n :=
    step_unique ha hb hc hd boundary_admissible hs (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
  exact step_obstruction _ _ hn.1 hr (he.symm.trans hx.symm)

end RootBlobImage
