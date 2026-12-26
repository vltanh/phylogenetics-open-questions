module

public import FiveCycleImages.Inverse

@[expose] public noncomputable section

namespace FiveCycleImages


def recover04 (h : Bool) (o : Obs9) : Params :=
  let b := o 1
  let y := (o 3 - o 0) / (b-1)
  let n := o 0 - y
  let t := o 2 + n
  let x := (o 5+n)/t
  let z := if h then (5*n+2*y*x^6*b^3)/(3*t*x^3*b)
    else o 8 / (x^3*b*(t+x^3*b^2*y))
  ⟨b,t,y,x,z⟩

private lemma forward (h : Bool) (p : Params) (hp : domain04 p) :
    member04 h (output04 h p) ∧ recover04 h (output04 h p) = p := by
  obtain ⟨hc, hx, hz⟩ := hp
  obtain ⟨hb, hb', ht, _, hy, _⟩ := show common _ _ _ from hc
  have hx' := hx.1
  have hu : 0 < p.t*p.x := by positivity
  have hv : p.t*p.x < p.t := mul_lt_of_lt_one_right ht hx.2
  have hx'' : p.t*p.x/p.t = p.x := by rw [mul_div_cancel_left₀ _ ht.ne']
  have ha : p.z*p.x^3*p.b*(p.t+p.x^3*p.b^2*p.y) /
      (p.x^3*p.b*(p.t+p.x^3*p.b^2*p.y)) = p.z := by
    rw [div_eq_iff (by positivity)]
    ring
  have hk : (5*((3*p.t*p.z*p.x^3*p.b-2*p.y*p.x^6*p.b^3)/5)+2*p.y*p.x^6*p.b^3)/
      (3*p.t*p.x^3*p.b) = p.z := by
    rw [div_eq_iff (by positivity)]
    ring
  cases h <;> simp [member04, recover04, output04, undo_y hb', hu, hv, hc, hx'', ha, hk, hz]
    <;> ring

private lemma backward (h : Bool) (o : Obs9) (ho : member04 h o) :
    domain04 (recover04 h o) ∧ output04 h (recover04 h o) = o := by
  let b := o 1
  let y := (o 3 - o 0)/(b-1)
  let n := o 0 - y
  let t := o 2 + n
  let r := o 5 + n
  let x := r/t
  let z := if h then (5*n+2*y*x^6*b^3)/(3*t*x^3*b) else o 8/(x^3*b*(t+x^3*b^2*y))
  change common b t y ∧ 0 < r ∧ r < t ∧ o 4 = b*t-n ∧ o 6 = b*r-n ∧ o 7 = n+b^3*y ∧
      (if h then unit ((5*n+2*y*x^6*b^3)/(3*t*x^3*b)) ∧ o 8 = b*t*x^3-2*n/3+y*b^3*x^6/3
        else n=b*t*x^3 ∧ unit (o 8/(x^3*b*(t+x^3*b^2*y)))) at ho
  obtain ⟨hc, hr, hr', he, hg, hh, hz⟩ := ho
  have hb := hc.1
  have ht := hc.2.2.1
  have hy := hc.2.2.2.2.1
  have hx : unit x := ⟨div_pos hr ht, (div_lt_one ht).mpr hr'⟩
  have hx' := hx.1
  have htx : t*x=r := mul_div_cancel₀ _ ht.ne'
  have hn : (if h then (3*t*z*x^3*b-2*y*x^6*b^3)/5 else b*t*x^3) = n := by
    split
    next hh' =>
      simp only [z, hh', ite_true]
      field_simp
      ring
    next hh' =>
      simp only [ite_eq_right hh'] at hz
      exact hz.1.symm
  have hu : unit z := by
    split at hz
    next hh' => simpa only [z, ite_eq_left hh'] using hz.1
    next hh' => simpa only [z, ite_eq_right hh'] using hz.2
  have hk : (if h then b*t*x^3-2*n/3+y*b^3*x^6/3 else z*x^3*b*(t+x^3*b^2*y)) = o 8 := by
    split
    next hh' =>
      simp only [ite_eq_left hh'] at hz
      exact hz.2.symm
    next hh' =>
      simp only [z, ite_eq_right hh']
      field_simp
  refine ⟨⟨hc, hx, hu⟩, ?_⟩
  change output04 h ⟨b,t,y,x,z⟩ = o
  unfold output04
  dsimp only
  rw [hn]
  apply obs9_eq
  · exact sub_add_cancel _ _
  · rfl
  · exact add_sub_cancel_right _ _
  · exact return_d hc.2.1 rfl rfl
  · exact he.symm
  · rw [htx]
    exact add_sub_cancel_right _ _
  · rw [mul_assoc, htx, hg]
  · exact hh.symm
  · exact hk

/-- Pendant B under the strict stochastic domain. -/
theorem pendant_B_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 false (output04 false p)) ∧
    (member04 false o ↔ ∃! p : Params, domain04 p ∧ output04 false p = o) := by
  exact image_test _ _ _ _ (forward false) (backward false) o

/-- Arc incident to the hybrid, on the B side. -/
theorem hybrid_arc_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 true (output04 true p)) ∧
    (member04 true o ↔ ∃! p : Params, domain04 p ∧ output04 true p = o) := by
  exact image_test _ _ _ _ (forward true) (backward true) o

end FiveCycleImages
