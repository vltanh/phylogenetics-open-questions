module

public import FiveCycleImages.Inverse

@[expose] public noncomputable section

namespace FiveCycleImages


def recover6 (o : Obs8) : Params :=
  let b := o 1
  let y := (o 4-o 0)/(b-1)
  let n := o 0-y
  let r := o 3+n
  ⟨b,o 2+n,y,Real.sqrt (n/(b*r)),r⟩

private lemma forward (p : Params) (hp : domain6 p) :
    member6 (output6 p) ∧ recover6 (output6 p) = p := by
  obtain ⟨hc, hx, hsq, hz, hz'⟩ := hp
  have hq : p.b*p.z*p.x^2/(p.b*p.z) = p.x^2 :=
    mul_div_cancel_left₀ _ (mul_pos hc.1 hz).ne'
  have hu : p.x^2 < 1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
  simp [member6, output6, recover6, undo_y hc.2.1, hc, hz, hz', hq, hsq, hu, Real.sqrt_sq hx.1.le]

private lemma backward (o : Obs8) (ho : member6 o) :
    domain6 (recover6 o) ∧ output6 (recover6 o) = o := by
  let b := o 1
  let y := (o 4-o 0)/(b-1)
  let n := o 0-y
  let t := o 2+n
  let r := o 3+n
  let Q := n/(b*r)
  change common b t y ∧ 0 < r ∧ r < t ∧ b^2 < Q ∧ Q < 1 ∧
      o 5 = b*t-n ∧ o 6 = b*r-n ∧ o 7 = n+b^3*y/Q at ho
  obtain ⟨hc, hr, hr', hsq, hu, hf, hg, hk⟩ := ho
  have hq := (sq_nonneg b).trans_lt hsq
  have hx := Real.sq_sqrt hq.le
  have hn : b*r*Q = n := mul_div_cancel₀ _ (mul_pos hc.1 hr).ne'
  change domain6 ⟨b,t,y,Real.sqrt Q,r⟩ ∧ output6 ⟨b,t,y,Real.sqrt Q,r⟩ = o
  refine ⟨⟨hc, sqrt_unit hq hu, ?_, hr, hr'⟩, ?_⟩
  · dsimp only
    rw [hx]
    exact hsq
  unfold output6
  dsimp only
  rw [hx, hn]
  apply obs8_eq
  · exact sub_add_cancel _ _
  · rfl
  · exact add_sub_cancel_right _ _
  · exact add_sub_cancel_right _ _
  · exact return_d hc.2.1 rfl rfl
  · exact hf.symm
  · exact hg.symm
  · exact hk.symm

/-- Central cycle root on CD. -/
theorem central_arc_image (o : Obs8) :
    (∀ p : Params, domain6 p → member6 (output6 p)) ∧
    (member6 o ↔ ∃! p : Params, domain6 p ∧ output6 p = o) := by
  exact image_test _ _ _ _ forward backward o

end FiveCycleImages
