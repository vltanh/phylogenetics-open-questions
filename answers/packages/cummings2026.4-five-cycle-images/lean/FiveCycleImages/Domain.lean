module

public import FiveCycleImages.Affine

@[expose] public noncomputable section

namespace FiveCycleImages


lemma domain_forced04 (h : Bool) (p : Params)
    (hm : member04 h (output04 h p)) : domain04 p := by
  have hb : p.b < 1 := hm.1.2.1
  cases h <;> simp [member04, output04, undo_y hb] at hm
  · obtain ⟨hc,hu,hv,_,_,hz⟩ := hm
    have ht := hc.2.2.1
    have hy := hc.2.2.2.2.1
    have hb0 := hc.1
    have hx := pos_of_mul_pos_right hu ht.le
    have h1 : p.x < 1 := (mul_lt_mul_iff_right₀ ht).mp (by simpa using hv)
    have ha : p.z*p.x^3*p.b*(p.t+p.x^3*p.b^2*p.y) /
        (p.x^3*p.b*(p.t+p.x^3*p.b^2*p.y)) = p.z := by
      rw [div_eq_iff (by positivity)]
      ring
    simp only [mul_div_cancel_left₀ _ ht.ne', ha] at hz
    exact ⟨hc, ⟨hx,h1⟩, hz⟩
  obtain ⟨hc,hu,hv,_,hz,_⟩ := hm
  have ht := hc.2.2.1
  have hb0 := hc.1
  have hx := pos_of_mul_pos_right hu ht.le
  have h1 : p.x < 1 := (mul_lt_mul_iff_right₀ ht).mp (by simpa using hv)
  have hk : (5*((3*p.t*p.z*p.x^3*p.b-2*p.y*p.x^6*p.b^3)/5)+2*p.y*p.x^6*p.b^3)/
      (3*p.t*p.x^3*p.b) = p.z := by
    rw [div_eq_iff (by positivity)]
    ring
  simp only [mul_div_cancel_left₀ _ ht.ne', hk] at hz
  exact ⟨hc, ⟨hx,h1⟩, hz⟩

lemma domain_forced1 (p : Params)
    (hm : member1 (output1 p)) : domain1 p := by
  have hb : p.b < 1 := hm.1.2.1
  have hb0 : 0 < p.b := hm.1.1
  have hden : 0 < 1-p.b^3 := sub_pos.mpr (pow_lt_one₀ hb0.le hb (by decide))
  simp [member1, output1, mul_div_cancel_right₀ _ hden.ne'] at hm
  obtain ⟨hc,hx,hx',hz,hl⟩ := hm
  have hg := hz.trans hl
  exact ⟨hc,hx,hx',pos_of_mul_pos_left hz hg.le,
    (mul_lt_mul_iff_left₀ hg).mp (by simpa using hl)⟩

lemma domain_forced5 (p : Params) (hx : 0 ≤ p.x)
    (hm : member5 (output5 p)) : domain5 p := by
  have hb : p.b < 1 := hm.1.2.1
  have ha (a : ℝ) : (p.b*p.y-a-p.b*(p.y-a))/(p.b-1) = a := by
    rw [div_eq_iff (sub_ne_zero.mpr hb.ne)]
    ring
  simp [member5, output5, ha] at hm
  obtain ⟨hc,hz,hQ,hsq,_⟩ := hm
  have hq : p.b*p.x^2*p.z/(p.b*p.z) = p.x^2 := by
    rw [div_eq_iff (mul_pos hc.1 hz).ne']
    ring
  rw [hq] at hQ hsq
  have hu : unit p.x := by
    have h1 := hQ.1
    have h2 := hQ.2
    constructor <;> nlinarith
  exact ⟨hc,hu,hz,hsq⟩

lemma domain_forced6 (p : Params) (hx : 0 ≤ p.x)
    (hm : member6 (output6 p)) : domain6 p := by
  have hb : p.b < 1 := hm.1.2.1
  simp [member6, output6, undo_y hb] at hm
  obtain ⟨hc,hz,hz',hsq,hQ,_⟩ := hm
  have hq : p.b*p.z*p.x^2/(p.b*p.z) = p.x^2 := mul_div_cancel_left₀ _ (mul_pos hc.1 hz).ne'
  rw [hq] at hsq hQ
  have hu : unit p.x := by constructor <;> nlinarith
  exact ⟨hc,hu,hsq,hz,hz'⟩

end FiveCycleImages
