module

public import FiveCycleImages.Inverse

@[expose] public noncomputable section

namespace FiveCycleImages


def recover5 (o : Obs9) : Params :=
  let b := o 1
  let p := (o 3 - b*o 0)/(b-1)
  let v := o 5-p
  ⟨b,o 2-p,o 0+p,Real.sqrt ((o 8-p)/(b*v)),v⟩

private lemma forward (p : Params) (hp : domain5 p) :
    member5 (output5 p) ∧ recover5 (output5 p) = p := by
  obtain ⟨hc, hx, hz, hsq⟩ := hp
  have hb := hc.1
  have hb' := hc.2.1
  have hu : unit (p.x^2) := ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 (by decide)⟩
  have hq : p.b*p.x^2*p.z/(p.b*p.z) = p.x^2 := by
    rw [div_eq_iff (by positivity)]
    ring
  have ha (a : ℝ) : (p.b*p.y-a-p.b*(p.y-a))/(p.b-1) = a := by
    rw [div_eq_iff (sub_ne_zero.mpr hb'.ne)]
    ring
  have hh : (p.x^2)^3 = p.x^6 := by ring
  simp [member5, output5, recover5, ha, hc, hz, hq, hu, hsq, Real.sqrt_sq hx.1.le, hh]

private lemma backward (o : Obs9) (ho : member5 o) :
    domain5 (recover5 o) ∧ output5 (recover5 o) = o := by
  let b := o 1
  let p := (o 3 - b*o 0)/(b-1)
  let y := o 0+p
  let t := o 2-p
  let v := o 5-p
  let Q := (o 8-p)/(b*v)
  change common b t y ∧ 0 < v ∧ unit Q ∧ v^2 < t^2*Q ∧ p=y*b^3*Q^3 ∧
      o 4=b*t+p ∧ o 6=b^3*y-p ∧ o 7=b*v+p at ho
  obtain ⟨hc, hv, hq, hsq, hp, he, hg, hh⟩ := ho
  have hx := Real.sq_sqrt hq.1.le
  have hx6 : Real.sqrt Q ^ 6 = Q^3 := by rw [show Real.sqrt Q ^ 6 = (Real.sqrt Q ^ 2)^3 by ring, hx]
  have hd : p * (b-1) = o 3 - b*o 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hc.2.1.ne)
  have hk : Q * (b*v) = o 8-p := div_mul_cancel₀ _ (mul_pos hc.1 hv).ne'
  change domain5 ⟨b,t,y,Real.sqrt Q,v⟩ ∧ output5 ⟨b,t,y,Real.sqrt Q,v⟩ = o
  refine ⟨⟨hc, sqrt_unit hq.1 hq.2, hv, ?_⟩, ?_⟩
  · dsimp only
    rw [hx]
    exact hsq
  unfold output5
  dsimp only
  rw [hx6, ← hp, hx]
  apply obs9_eq
  · exact add_sub_cancel_right _ _
  · rfl
  · exact sub_add_cancel _ _
  · dsimp only [y]
    linarith
  · exact he.symm
  · exact sub_add_cancel _ _
  · exact hg.symm
  · exact hh.symm
  · linarith

/-- Root on the next arc BC. -/
theorem next_arc_image (o : Obs9) :
    (∀ p : Params, domain5 p → member5 (output5 p)) ∧
    (member5 o ↔ ∃! p : Params, domain5 p ∧ output5 p = o) := by
  exact image_test _ _ _ _ forward backward o

end FiveCycleImages
