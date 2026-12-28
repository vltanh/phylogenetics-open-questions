module

public import FiveCycleImages.Inverse

@[expose] public noncomputable section

namespace FiveCycleImages


def recover1 (o : Obs8) : Params :=
  let b := o 1
  let y := o 0/(1-b^3)
  ⟨b,o 2-y*b^3,y,o 5-y*b^3,o 7/o 6⟩

private lemma forward (p : Params) (hp : domain1 p) :
    member1 (output1 p) ∧ recover1 (output1 p) = p := by
  obtain ⟨hc, hx, hx', hz⟩ := hp
  have hb := hc.1
  have hy := hc.2.2.2.2.1
  have hden : 0 < 1-p.b^3 := sub_pos.mpr (pow_lt_one₀ hb.le hc.2.1 (by decide))
  have hg : 0 < p.b*p.x+p.y*p.b^3 := by positivity
  have hu := mul_pos hz.1 hg
  have hv := mul_lt_of_lt_one_left hg hz.2
  simp [member1, output1, recover1, mul_div_cancel_right₀ _ hden.ne',
    mul_div_cancel_right₀ _ hg.ne', hc, hx, hx', hu, hv]

private lemma backward (o : Obs8) (ho : member1 o) :
    domain1 (recover1 o) ∧ output1 (recover1 o) = o := by
  let b := o 1
  let y := o 0/(1-b^3)
  let t := o 2-y*b^3
  let w := o 5-y*b^3
  change common b t y ∧ 0 < w ∧ w < t ∧ 0 < o 7 ∧ o 7 < o 6 ∧
      o 3 = b*y*(1-b^2) ∧ o 4 = b*t+y*b^3 ∧ o 6 = b*w+y*b^3 at ho
  obtain ⟨hc, hw, hw', hk, hk', hd, he, hg⟩ := ho
  have hden : 0 < 1-b^3 := sub_pos.mpr (pow_lt_one₀ hc.1.le hc.2.1 (by decide))
  have hv := hk.trans hk'
  change domain1 ⟨b,t,y,w,o 7/o 6⟩ ∧ output1 ⟨b,t,y,w,o 7/o 6⟩ = o
  refine ⟨⟨hc, hw, hw', div_pos hk hv, (div_lt_one hv).mpr hk'⟩, ?_⟩
  unfold output1
  dsimp only
  apply obs8_eq
  · exact div_mul_cancel₀ _ hden.ne'
  · rfl
  · exact sub_add_cancel _ _
  · exact hd.symm
  · exact he.symm
  · exact sub_add_cancel _ _
  · exact hg.symm
  · rw [← hg, div_mul_cancel₀ _ hv.ne']

/-- Pendant C. -/
theorem pendant_C_image (o : Obs8) :
    (∀ p : Params, domain1 p → member1 (output1 p)) ∧
    (member1 o ↔ ∃! p : Params, domain1 p ∧ output1 p = o) := by
  exact image_test _ _ _ _ forward backward o

end FiveCycleImages
